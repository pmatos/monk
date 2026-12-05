"""Decode the independent observations made by the native test process.

A handle record contains an allocation's actual base and bytes at that
instant. A scripted pointer reply is checked against the base recorded
after the reply's actions. Reuse that correspondence when the pointer is
passed back to C outside its allocation's bounds.
"""

import re

import float_text
import world_final
import world_script
from refine import float_format
from world_region import read_regions
from world_stubs import name_bytes

MASK = (1 << 64) - 1
BITS = re.compile(r"[0-9a-f]{32}")
PTR_TYPE = re.compile(r"ptr(?:\(([0-9]+)\))?")


def unpack(fields):
    if len(fields) < 3 or BITS.fullmatch(fields[2]) is None:
        raise ValueError("malformed native value")
    if fields[3:] and not PTR_TYPE.fullmatch(fields[1]):
        raise ValueError("unexpected projection on a numeric native value")
    return fields[1], int(fields[2], 16), fields[3:]


def signed(bits, width):
    sign = 1 << (width - 1)
    return (bits ^ sign) - sign


def scalar(ty, bits):
    if ty == "i1" and bits <= 1:
        return ("false", "true")[bits]
    if ty in ("i8", "i16", "i32", "i64", "i128"):
        w = int(ty[1:])
        if bits < 1 << w:
            return str(signed(bits, w))
    if ty in ("f32", "f64"):
        e, m = float_format(ty)
        if bits < 1 << (e + m + 1):
            return float_text.spell(e, m, bits)
    raise ValueError(f"unknown or incorrectly sized native value {ty} {bits:x}")


def project(memory, addr, handles, returned, *, private=False):
    if addr > MASK:
        raise ValueError("native pointer overflows a machine word")
    scripted = returned.get((memory, addr))
    if scripted is not None:
        m = world_script.PTR.fullmatch(scripted)
        if m[1] == "none" or handles[int(m[1])].live:
            return scripted
    retired = scripted is not None
    for h, r in enumerate(handles):
        off = (addr - r.address) & MASK
        if r.memory == memory and (off == 0 or off < r.size):
            if r.live:
                return f"ptr({h}, {off})"
            retired = True
    return "poison" if retired or private else f"ptr(none, {signed(addr, 64)})"


def checked_pointer(fields, memory, bits, handles):
    if fields == ["poison"]:
        return "poison"
    if len(fields) != 2 or not re.fullmatch(r"0|-?[1-9][0-9]*", fields[1]):
        raise ValueError("invalid native pointer projection")
    h, off = fields
    base = 0
    if h != "none":
        if not h.isdecimal() or int(h) >= len(handles):
            raise ValueError("native pointer names an absent handle")
        region = handles[int(h)]
        if not region.live or region.memory != memory:
            raise ValueError("native pointer names an unavailable allocation")
        base = region.address
    if bits != (base + int(off)) & MASK:
        raise ValueError("native pointer projection disagrees with machine bits")
    return f"ptr({h}, {off})"


def value(arg, handles, returned):
    ty, bits, metadata = arg
    m = PTR_TYPE.fullmatch(ty)
    if m:
        mem = int(m[1] or 0)
        result = (
            checked_pointer(metadata, mem, bits, handles)
            if metadata
            else project(mem, bits, handles, returned)
        )
    else:
        result = scalar(ty, bits)
    return {"type": ty, "value": result}


def check_reply(arg, word, handles, returned):
    ty, bits, metadata = arg
    if word == "poison":
        # The world's fixed reply is poison. The C stub supplies one defined
        # representative of this value to the concrete caller.
        return {"type": ty, "value": word}
    if m := PTR_TYPE.fullmatch(ty):
        memory = int(m[1] or 0)
        ptr = world_script.PTR.fullmatch(word)
        if not ptr:
            raise ValueError("scripted reply is not a pointer")
        handle, offset = ptr.groups()
        base = 0
        if handle != "none":
            i = int(handle)
            if i >= len(handles) or handles[i].memory != memory:
                raise ValueError("scripted pointer has no matching native handle")
            base = handles[i].address
        if bits != (base + int(offset)) & MASK:
            raise ValueError("native pointer reply differs from the scripted answer")
        # The observer projects a pointer into a freed allocation as poison.
        dangling = handle != "none" and not handles[int(handle)].live
        expected = "poison" if dangling else word
        if metadata and checked_pointer(metadata, memory, bits, handles) != expected:
            raise ValueError(
                "native pointer reply provenance differs from its scripted answer"
            )
        returned[memory, bits] = word
    elif scalar(ty, bits) != word:
        raise ValueError("native result bits differ from the scripted answer")
    return {"type": ty, "value": word}


def check_actions(before, after, actions, *, provenance=False):
    """Check that the actual post-call bytes and lifetimes realize each action."""
    current = [(r, bytearray(r.units), r.live) for r in before]
    tags = [dict(r.fragments) for r in before]
    for a in actions:
        if a["kind"] == "alloc":
            i = len(current)
            if i >= len(after):
                raise ValueError("the scripted allocation has no native handle")
            r = after[i]
            if (r.kind, r.memory, r.size, r.align) != (
                "heap",
                a["memory"],
                a["size"],
                a["align"],
            ) or r.address % r.align:
                raise ValueError("native allocation differs from its scripted shape")
            # New bytes may be any concrete representation of poison. Track
            # only written offsets so an untouched byte imposes no constraint.
            current.append((r, {}, True))
            tags.append({})
            continue
        i = a["handle"]
        if i >= len(current):
            raise ValueError("action names an absent native handle")
        r, data, live = current[i]
        if not live:
            raise ValueError("action uses a retired allocation")
        if a["kind"] == "free":
            if r.kind != "heap":
                raise ValueError("world freed a non-heap allocation")
            current[i] = (r, data, False)
            continue
        if a["offset"] + len(a["units"]) > r.size:
            raise ValueError("world store is outside its allocation")
        for j, u in enumerate(a["units"], a["offset"]):
            if m := world_script.FRAG.fullmatch(u):
                memory, h, offset, n = m.groups()
                base = 0
                if h != "none":
                    k = int(h)
                    if k >= len(current) or current[k][0].memory != int(memory):
                        raise ValueError("world fragment names an absent handle")
                    base = current[k][0].address
                tags[i][j] = u
                byte = (
                    0
                    if int(n) >= 8
                    else ((base + int(offset)) & MASK) >> (8 * int(n)) & 255
                )
            elif u == "poison":
                tags[i].pop(j, None)
                # Only this newly written unit is unconstrained.
                byte = after[i].units[j] if after[i].live else 0
            else:
                tags[i].pop(j, None)
                byte = int(u, 16) & 255
            data[j] = byte
    if len(current) != len(after):
        raise ValueError("unexpected number of native handles after world actions")
    for (r, data, live), actual, tagged in zip(current, after, tags):
        if (r.address, r.kind, r.memory, r.size, r.align, live) != (
            actual.address,
            actual.kind,
            actual.memory,
            actual.size,
            actual.align,
            actual.live,
        ):
            raise ValueError(
                "native allocation identity or lifetime changed unexpectedly"
            )
        if live and provenance:
            for pos, unit in list(tagged.items()):
                m = world_script.FRAG.fullmatch(unit)
                if m and m[2] != "none" and not after[int(m[2])].live:
                    tagged[pos] = "poison"
            if dict(actual.fragments) != tagged:
                raise ValueError("native provenance differs after scripted actions")
        if live:
            checked = data.items() if isinstance(data, dict) else enumerate(data)
            if any(actual.units[i] != b for i, b in checked):
                raise ValueError("native bytes differ after scripted actions")


def read(
    text: str, script: str, *, stopped=False, nocallback=False, require_provenance=False
):
    """Read interleaved calls and callback returns without using the Python call stack."""
    stream = iter(text.splitlines())
    trace = []
    destination = trace
    frames = []
    returned = {}
    answers = world_script.read(script)
    events = responses = 0

    end_of_run = object()

    def advance():
        line = next(stream, None)
        if line is None and stopped:
            return [end_of_run]
        fields = line.split() if line is not None else []
        if not fields:
            raise ValueError("incomplete native world report")
        return fields

    def records(fields, tag):
        if tag == "H":
            return read_regions(fields, advance)
        rows = []
        while fields[0] == tag:
            arg = unpack(fields)
            if provenance and PTR_TYPE.fullmatch(arg[0]) and not arg[2]:
                raise ValueError("missing native pointer projection")
            rows.append(arg)
            fields = advance()
        return rows, fields

    def checked(args, words, handles):
        if len(args) != len(words):
            raise ValueError("incorrect number of native values")
        return [check_reply(a, w, handles, returned) for a, w in zip(args, words)]

    def name(fields, start):
        if len(fields) not in (start, start + 1):
            raise ValueError("malformed native symbol")
        return bytes.fromhex(fields[start] if len(fields) > start else "").decode()

    fields = advance()
    provenance = fields == ["world-provenance", "1"]
    if provenance:
        fields = advance()
    elif require_provenance and fields != [end_of_run]:
        raise ValueError("missing native provenance report")
    while True:
        tag = fields[0]
        if tag is end_of_run:
            # Koan can trap between completed acts or inside an invoked callback.
            # EOF anywhere inside a typed observer record is a malformed report.
            if frames and frames[-1]["callback"] is None:
                raise ValueError("native run stopped inside an incomplete event")
            return tuple(trace), ()
        if tag == "return":
            if (
                frames
                or nocallback
                or fields[1:] != [str(events), str(responses)]
                or responses != len(answers)
            ):
                raise ValueError("native world did not consume the complete script")

            def final_line():
                line = next(stream, None)
                if line is None:
                    return [end_of_run]
                if not line.split():
                    raise ValueError("empty record in final native state")
                return line.split()

            final, end = read_regions(final_line(), final_line)
            if end[0] == "identities":
                return tuple(trace), world_final.read(
                    final, end, final_line, end_of_run
                )
            if provenance:
                raise ValueError("missing final native allocation identities")
            if end != [end_of_run]:
                raise ValueError("unexpected record in final native state")
            return tuple(trace), tuple(final)

        if tag == "back":
            if not frames or frames[-1]["callback"] is None:
                raise ValueError("unexpected callback return")
            frame = frames[-1]
            args, fields = records(advance(), "K")
            handles, fields = records(fields, "H")
            if fields != ["resume"]:
                raise ValueError("missing callback return state")
            frame["callback"]["returned"] = {
                "values": [value(a, handles, returned) for a in args],
                "seen": [r.seen() for r in handles],
            }
            frame.update(before=handles, callback=None)
            destination = frame["destination"]
            fields = advance()
            continue

        if tag == "response":
            if not frames or frames[-1]["callback"] is not None:
                raise ValueError("unexpected response outside a suspended event")
            if fields[1:] != [str(responses)] or responses >= len(answers):
                raise ValueError("unexpected native response index")
            frame = frames[-1]
            answer = answers[responses]
            responses += 1
            if advance() != ["post"]:
                raise ValueError("missing native post-action state")
            after, fields = records(advance(), "H")
            check_actions(frame["before"], after, answer.actions, provenance=provenance)
            if answer.callback is not None:
                if frame["act"]["event"]["kind"] != "call" or fields[0] != "callback":
                    raise ValueError("expected native callback invocation")
                callee = name(fields, 1)
                if callee.encode() != name_bytes(answer.callback):
                    raise ValueError("native callback differs from the scripted callee")
                args, fields = records(advance(), "C")
                broken_promise = fields == ["nocallback"]
                if fields != ["invoke"] and not broken_promise:
                    raise ValueError("missing callback entry")
                cb = {
                    "callee": callee,
                    "actions": answer.actions,
                    "args": checked(args, answer.words, after),
                    "trace": [],
                }
                frame["act"].setdefault("callbacks", []).append(cb)
                frame["callback"] = cb
                if broken_promise:
                    if not nocallback or next(stream, None) is not None:
                        raise ValueError("unexpected nocallback termination")
                    return tuple(trace), ()
                destination = cb["trace"]
            else:
                args, fields = records(fields, "R")
                if fields != ["end", str(frame["index"])]:
                    raise ValueError("missing end of native event")
                frame["act"]["answer"] = {
                    "values": checked(args, answer.words, after),
                    "actions": answer.actions,
                }
                frames.pop()
                destination = frame["destination"]
            fields = advance()
            continue

        if tag not in ("call", "load", "store") or (
            frames and frames[-1]["callback"] is None
        ):
            raise ValueError("unexpected native event")
        if len(fields) < 2 or fields[1] != str(events):
            raise ValueError("unexpected native event index")
        header = fields
        args, fields = records(advance(), "A")
        before, fields = records(fields, "H")
        if tag == "call":
            event = {
                "kind": "call",
                "callee": name(header, 2),
                "args": [value(a, before, returned) for a in args],
                "seen": [r.seen() for r in before],
            }
        else:
            if len(header) not in (4, 5, 6) or len(args) != 1:
                raise ValueError("invalid native volatile observation")
            if provenance and len(header) < 5:
                raise ValueError("missing native volatile location projection")
            memory = int(header[2])
            event = {
                "kind": "volatile-" + tag,
                "memory": memory,
                "location": (
                    checked_pointer(header[4:], memory, int(header[3], 16), before)
                    if header[4:]
                    else project(
                        memory, int(header[3], 16), before, returned, private=True
                    )
                ),
            }
            if tag == "load":
                event["type"] = args[0][0]
            else:
                event["value"] = value(args[0], before, returned)
        act = {"event": event}
        destination.append(act)
        frames.append(
            {
                "act": act,
                "before": before,
                "index": events,
                "callback": None,
                "destination": destination,
            }
        )
        events += 1
