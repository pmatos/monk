"""Emit the scripted responses of one case as C data and bounded native operations."""

import os

import koantext
import world_callbacks
import world_script
from world_stubs import FLOATS, WIDTHS


def c_bytes(data: bytes):
    return "{" + ", ".join(map(str, data + b"\0")) + "}"


def word(n: int):
    if not 0 <= n < 1 << 64:
        raise ValueError(f"{n} does not fit the x86-64 observer")
    return f"UINT64_C({n})"


def bits(n: int):
    lo = word(n & ((1 << 64) - 1))
    return f"(((monk_bits){word(n >> 64)} << 64) | {lo})" if n >> 64 else lo


def pointer(m: str, h: str, off: str):
    offset = word(int(off) % (1 << 64))
    if h == "none":
        return f"monk_world_raw({m}, {offset})"
    return f"monk_world_address({m}, {word(int(h))}, {offset})"


def tag(memory, h, off, address):
    handle = "SIZE_MAX" if h == "none" else word(int(h))
    return f'monk_world_tag({memory}, {handle}, "{int(off)}", {address})'


def reply(index: int, value: str):
    slot = f"result[{index}]"
    if value == "poison":
        return [f"{slot}.bits = 0;"]
    if m := world_script.PTR.fullmatch(value):
        memory = f"monk_pointer_memory({slot}.type)"
        return [
            f"{slot}.bits = {pointer(memory, *m.groups())};",
            f"{slot}.provenance = {tag(memory, *m.groups(), slot + '.bits')};",
        ]
    valid = {}
    for ty in (*WIDTHS, *FLOATS):
        try:
            n = world_script.scalar_bits(ty, value)
        except ValueError:
            continue
        valid.setdefault(n, []).append(ty)
    cases = []
    for n, types in valid.items():
        cond = " || ".join(f'!strcmp({slot}.type, "{t}")' for t in types)
        cases.append(f"if ({cond}) {slot}.bits = {bits(n)};")
    cases.append('monk_world_error("reply has wrong type");')
    return ["else ".join(cases)]


def effect(action):
    match action:
        case {"kind": "alloc", "memory": m, "size": n, "align": a}:
            return [f"monk_world_alloc({word(m)}, {word(n)}, {word(a)});"]
        case {"kind": "free", "handle": h}:
            return [f"monk_world_free({word(h)});"]
        case {"kind": "store", "handle": h, "offset": off, "units": us}:
            out = [f"monk_world_writable({word(h)}, {word(off)}, {word(len(us))});"]
            for i, unit in enumerate(us):
                at = f"{word(h)}, {word(off + i)}"
                if unit == "poison":
                    out.append(f"monk_world_byte({at}, 0);")
                elif m := world_script.FRAG.fullmatch(unit):
                    mem, handle, offset, index = m.groups()
                    address = pointer(word(int(mem)), handle, offset)
                    out.append(
                        f'monk_world_fragment({at}, {tag(word(int(mem)), handle, offset, address)}, "{int(index)}");'
                    )
                else:
                    # WUnit.resolve truncates a bits unit to the memory's width.
                    out.append(f"monk_world_byte({at}, {int(unit, 16) & 255});")
            return out
    raise ValueError(f"unknown action {action!r}")


def source(script: str, report_path, module_text="") -> str:
    answers = world_script.read(script)
    functions = (
        [f for f in koantext.Reader(module_text).module() if not f.scope]
        if module_text
        else []
    )
    by_name = {f.symbol: (i, f) for i, f in enumerate(functions)}
    targets = {a.callback for a in answers if a.callback is not None}
    missing = targets - by_name.keys()
    if missing:
        raise ValueError(f"world names an unknown callback {min(missing)}")
    wrappers = [
        line
        for name in sorted(targets)
        for line in world_callbacks.wrapper(by_name[name][1], by_name[name][0])
    ]
    lines = [
        '#include "world_observer.h"',
        f"const char monk_world_path[] = {c_bytes(os.fsencode(report_path))};",
        f"const char monk_world_symbols[] = {c_bytes(os.fsencode(str(report_path) + '.regions'))};",
        *wrappers,
        "int monk_world_replay(size_t index, int call, struct monk_value *result, size_t count) {",
        "    (void)call;",
        "    (void)result;",
        "    (void)count;",
        "    switch (index) {",
    ]
    for i, answer in enumerate(answers):
        lines.append(f"    case {i}: {{")
        if answer.actions or answer.callback is not None:
            lines.append(
                '        if (!call) monk_world_error("invalid volatile response");'
            )
        for action in answer.actions:
            lines.extend("        " + statement for statement in effect(action))
        if answer.callback is not None:
            idx, f = by_name[answer.callback]
            if any(word.startswith("ptr(none,") for word in answer.words):
                raise ValueError("callback pointer argument has no escaped handle")
            if len(f.params) != len(answer.words):
                raise ValueError(
                    f"{answer.callback}: callback has wrong argument count"
                )
            if f.params:
                lines += [
                    "        struct monk_value cb_args[] = {",
                    *(f'            {{"{t}",0,0}},' for t in f.params),
                    "        };",
                ]
                for j, v in enumerate(answer.words):
                    lines += [
                        "        " + z.replace("result[", "cb_args[")
                        for z in reply(j, v)
                    ]
            lines += [
                f"        monk_callback_{idx}({'cb_args' if f.params else 'NULL'},call == 2);",
                "        return 1;",
            ]
        else:
            lines.append(
                f'        if (count != {len(answer.words)}) monk_world_error("reply arity");'
            )
            for j, v in enumerate(answer.words):
                lines.extend("        " + statement for statement in reply(j, v))
            lines.append("        return 0;")
        lines.append("    }")
    lines += ['    default: monk_world_error("missing scripted reply");', "    }", "}"]
    return "\n".join(lines) + "\n"
