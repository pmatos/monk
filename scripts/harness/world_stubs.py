"""Generate typed C entry points for the harness's external calls.

Each entry point reads the arguments that the executable actually passes.
The script controls the result and the world actions. A variadic declaration
has an entry point per concrete list of extra types used by the module.
The real caller still uses its variadic calling convention.

An extra operand that a call marks `byval(i, @L)` names its stub's types
as `ptr byval(@L)`, and passes as a `byval` parameter does (#53's stage
7b).

A declaration whose address the module takes has its stub, which is that
address. A variadic one's address is a canonical stub that only stops the
run: a `call_indirect` that it reaches calls the stub for its own extra
types, so each such site that the declaration accepts gets one (#178).
"""

import re
from dataclasses import dataclass

import koantext
import world_aggregates
from world_aggregates import Layout

ESCAPE = re.compile(r'\\(?:"|\\|n|t|u\{([0-9a-f]+)\})')
FLOATS = {"f32": "float", "f64": "double"}
WIDTHS = {"i1": 1, "i8": 8, "i16": 16, "i32": 32, "i64": 64, "i128": 128}
POINTER = re.compile(r"ptr(?:\([0-9]+\))?")


def name_bytes(symbol: str) -> bytes:
    name = symbol[1:]
    if name.startswith('"'):

        def unescape(m):
            if m[1] is not None:
                return chr(int(m[1], 16))
            return {'\\"': '"', "\\\\": "\\", "\\n": "\n", "\\t": "\t"}[m[0]]

        name = ESCAPE.sub(unescape, name[1:-1])
    return name.encode("utf-8")


@dataclass(frozen=True)
class Stub:
    name: bytes
    operands: tuple[str, ...]
    results: tuple[str, ...]
    result_attrs: tuple[tuple[str, ...], ...]
    extras: tuple[str, ...] | None

    nocallback: bool
    byvals: tuple[Layout | None, ...] = ()
    sret: Layout | None = None

    @property
    def label(self):
        base = "__monk_world_call_" + self.name.hex()
        if self.extras is not None:
            base += "_v" + ",".join(self.extras).encode("ascii").hex()
        return base


@dataclass(frozen=True)
class Trap:
    """The canonical address of a variadic declaration, which C must not
    call: no stub of its own extra types stands behind it."""

    name: bytes

    @property
    def label(self):
        return "__monk_world_addr_" + self.name.hex()


def taken(module: koantext.TopLevelItems) -> set[str]:
    """The declarations whose address the module takes, by `funcaddr` or
    in a global's initializer."""
    out = set()
    for f in module.functions:
        for op in f.ops:
            if op.name == "funcaddr" and op.attrs:
                out.add(op.attrs[0])
    for attrs in module.globals.values():
        for attr in attrs:
            tokens = koantext.tokens(attr)
            if tokens[0].text == "addr":
                out.add(tokens[2].text)
    return out & module.declarations.keys()


def accepts(decl, op) -> bool:
    """Whether the `call_indirect` site `op` may pick the declaration: its
    arguments have the declaration's parameter types, followed by any
    others when it is variadic, and its results are the declaration's."""
    params = tuple(t for _, t in decl.params)
    args = op.operands[1:]
    fits = args == params or (decl.variadic and args[: len(params)] == params)
    return fits and op.results == decl.results


def calls(text: str) -> dict[str, Stub | Trap]:
    module = koantext.read_top_level(text)
    found = {}
    declarations = module.declarations
    layouts = world_aggregates.layouts(text, module)

    def add(decl, operands, sites=()):
        marks = dict(world_aggregates.site(a) for a in sites)
        extras = None
        if decl.variadic:
            extras = tuple(
                t + (f" byval({marks[i]})" if i in marks else "")
                for i, t in enumerate(operands)
                if i >= len(decl.params)
            )
        byvals, sret = world_aggregates.marking(decl, layouts)
        if marks:
            byvals = byvals + (None,) * (len(operands) - len(byvals))
            byvals = tuple(
                world_aggregates.marked((f"byval({marks[i]})",), "byval", layouts)
                if i in marks
                else b
                for i, b in enumerate(byvals)
            )
        stub = Stub(
            name_bytes(decl.symbol),
            operands,
            decl.results,
            decl.result_attrs,
            extras,
            decl.nocallback,
            byvals if any(byvals) else (),
            sret,
        )
        found[stub.label] = stub

    addressed = [declarations[n] for n in sorted(taken(module))]
    for decl in addressed:
        if decl.variadic:
            trap = Trap(name_bytes(decl.symbol))
            found[trap.label] = trap
        else:
            add(decl, tuple(t for _, t in decl.params))
    for f in module.functions:
        for op in f.ops:
            if op.name == "call" and op.attrs:
                decl = declarations.get(op.attrs[0])
                if decl is not None:
                    add(decl, op.operands, op.attrs[1:])
            if op.name == "call_indirect":
                for decl in addressed:
                    if decl.variadic and accepts(decl, op):
                        add(decl, op.operands[1:])
    return found


def c_type(ty: str) -> str:
    if ty in FLOATS:
        return FLOATS[ty]
    if POINTER.fullmatch(ty):
        return "uintptr_t"
    if ty in WIDTHS:
        return "monk_bits" if ty == "i128" else "uint64_t"
    raise ValueError(f"the native world cannot represent {ty}")


def as_bits(ty: str, arg: str) -> str:
    if ty in FLOATS:
        return f"monk_{ty}_bits({arg})"
    width = WIDTHS.get(ty, 64)
    if width == 1:
        return f"({arg} & 1)"
    if width < 64:
        return f"(uint{width}_t){arg}"
    return arg


def from_bits(ty: str, attrs: tuple[str, ...], val: str) -> str:
    if ty in FLOATS:
        return f"monk_bits_{ty}({val})"
    width = WIDTHS.get(ty, 64)
    if "sext" in attrs and width < 64:
        if width == 1:
            return f"-(uint64_t)({val} & 1)"
        return f"(uint64_t)(int{width}_t){val}"
    return as_bits(ty, val)


def result_declaration(label, types):
    returns = [c_type(t) for t in types]
    if len(returns) > 1:
        result_type = "struct result_" + label
        fields = [
            ("_Alignas(8) " if t != "monk_bits" else "") + f"{t} v{i};"
            for i, t in enumerate(returns)
        ]
        lines = [result_type + " {", *("    " + field for field in fields), "};"]
    else:
        result_type = returns[0] if returns else "void"
        lines = []
    return result_type, lines


def emit_stub(s: Stub) -> str:
    if s.sret is not None or s.byvals:
        return emit_marked(s)
    result_type, lines = result_declaration(s.label, s.results)
    params = ", ".join(f"{c_type(t)} a{i}" for i, t in enumerate(s.operands))
    lines += [f"{result_type} {s.label}({params or 'void'}) {{"]
    bytes_ = ", ".join(map(str, s.name)) or "0"
    lines += [f"    static const unsigned char name[] = {{{bytes_}}};"]
    if s.operands:
        lines.append("    struct monk_value args[] = {")
        for i, t in enumerate(s.operands):
            tag = f"__monk_prov_in({i}, a{i})" if POINTER.fullmatch(t) else "0"
            lines.append(f'        {{"{t}", {as_bits(t, f"a{i}")}, {tag}}},')
        lines.append("    };")
    if s.results:
        lines.append("    struct monk_value result[] = {")
        lines.extend(f'        {{"{t}", 0, 0}},' for t in s.results)
        lines.append("    };")
    args = "args" if s.operands else "NULL"
    res = "result" if s.results else "NULL"
    lines.append(
        f"    monk_world_call(name, {len(s.name)}, {args}, {len(s.operands)}, "
        f"{res}, {len(s.results)}, {int(s.nocallback)});"
    )
    for i, t in enumerate(s.results):
        if POINTER.fullmatch(t):
            lines.append(f"    __monk_prov_out({i}, result[{i}].provenance);")
    values = [
        from_bits(t, s.result_attrs[i], f"result[{i}].bits")
        for i, t in enumerate(s.results)
    ]
    if len(values) > 1:
        lines.append(f"    return ({result_type}){{" + ", ".join(values) + "};")
    elif values:
        lines.append(f"    return {values[0]};")
    lines.append("}")
    return "\n".join(lines)


def world_value(t: str, i: int) -> str:
    """The world's view of the scalar argument `a{i}` of type `t`."""
    tag = f"__monk_prov_in({i}, a{i})" if POINTER.fullmatch(t) else "0"
    return f'{{"{t}", {as_bits(t, f"a{i}")}, {tag}}}'


def results_in_memory(types) -> bool:
    """Whether the structure of `result_declaration` for several results
    comes back in memory, whose address C passes first."""
    return len(types) > 1 and sum(16 if t == "i128" else 8 for t in types) > 16


def emit_marked(s: Stub) -> str:
    """The entry point of a declaration with a `byval` parameter or an
    `sret` result (#53's stage 8), as `world_aggregates` says. It copies
    each `byval` aggregate into memory of a frame of its own, from its
    source as the call's packet names it, checks that the native call
    brought the same bytes, and hands the world the `sret` slot and then
    each argument, a copy's address for a `byval` one, as koan-ref's
    `hiddenSlots` does; the world fills the slot by its actions."""
    by = s.sret
    hidden = by is not None and by.ret is None or results_in_memory(s.results)
    decls, passed = world_aggregates.passed(
        s.label, s.operands, s.byvals, hidden, c_type
    )
    if by is not None:
        result_type, lines = world_aggregates.returned_type(s.label + "_r", by)
        results = ()
    else:
        result_type, lines = result_declaration(s.label, s.results)
        results = s.results
    lines = decls + lines
    params = ", ".join(f"{t} {n}" for p in passed for t, n in p.params)
    lines += [f"{result_type} {s.label}({params or 'void'}) {{"]
    bytes_ = ", ".join(map(str, s.name)) or "0"
    lines += [f"    static const unsigned char name[] = {{{bytes_}}};"]
    lines += [
        "    unsigned char frame_key;",
        "    uintptr_t frame = (uintptr_t)&frame_key;",
        "    monk_prov_answer_in(frame);",
    ]
    values = []
    if by is not None:
        lines.append("    uintptr_t slot = monk_prov_slot_address();")
        values.append(f'{{"{s.results[0]}", slot, monk_prov_slot_tag()}}')
    for i, (t, p) in enumerate(zip(s.operands, passed)):
        if p.by is None:
            values.append(world_value(t, i))
            continue
        a = p.by
        copy = f"copy{i}"
        lines += [
            f"    _Alignas({a.align}) unsigned char {copy}[{max(a.size, 1)}];",
            f"    memset({copy}, 0, sizeof {copy});",
            *(f"    memcpy({copy} + {o}, &{n}, {k});" for o, k, n in p.pieces),
            (
                f"    monk_prov tag{i} = __monk_prov_stack(frame, {a.memory}, "
                f"(uintptr_t){copy}, {a.size}, {a.align});"
            ),
            f"    __monk_prov_byval({i}, tag{i}, (uintptr_t){copy}, {a.size});",
        ]
        differs = " || ".join(
            f"memcmp({copy} + {o}, &{n}, {k})" for o, k, n in p.pieces
        )
        if differs:
            reason = f"byval argument {i} came in bytes other than its source's"
            lines.append(f'    if ({differs}) monk_world_error("{reason}");')
        values.append(f'{{"{t}", (uintptr_t){copy}, tag{i}}}')
    if values:
        lines.append("    struct monk_value args[] = {")
        lines += [f"        {v}," for v in values]
        lines.append("    };")
    if results:
        lines.append("    struct monk_value result[] = {")
        lines.extend(f'        {{"{t}", 0, 0}},' for t in results)
        lines.append("    };")
    lines.append(
        f"    monk_world_call(name, {len(s.name)}, {'args' if values else 'NULL'}, "
        f"{len(values)}, {'result' if results else 'NULL'}, {len(results)}, "
        f"{int(s.nocallback)});"
    )
    lines.append("    __monk_world_leave(frame);")
    if by is not None:
        lines += world_aggregates.give_back(s.label + "_r", by, "slot")
    else:
        for i, t in enumerate(results):
            if POINTER.fullmatch(t):
                lines.append(f"    __monk_prov_out({i}, result[{i}].provenance);")
        got = [
            from_bits(t, s.result_attrs[i], f"result[{i}].bits")
            for i, t in enumerate(results)
        ]
        if len(got) > 1:
            lines.append(f"    return ({result_type}){{" + ", ".join(got) + "};")
        elif got:
            lines.append(f"    return {got[0]};")
    lines.append("}")
    return "\n".join(lines)


def c_string(data: bytes) -> str:
    """`data` as the body of an ASCII C string literal: an octal escape for
    each byte that is not printable or could start an escape or trigraph."""
    return "".join(
        chr(b) if 0x20 <= b < 0x7F and chr(b) not in '"\\?' else f"\\{b:03o}"
        for b in data
    )


def emit_trap(t: Trap) -> str:
    reason = (
        b"the canonical address of variadic declaration @" + t.name + b" was "
        b"called, but only a call_indirect of types it accepts can call it"
    )
    return f'void {t.label}(void) {{\n    monk_world_error("{c_string(reason)}");\n}}'


def emit(stub: Stub | Trap) -> str:
    return emit_trap(stub) if isinstance(stub, Trap) else emit_stub(stub)


def source(text: str) -> str:
    stubs = calls(text)
    return (
        '#include "world_observer.h"\n\n'
        + "\n\n".join(emit(stubs[label]) for label in sorted(stubs))
        + "\n"
    )
