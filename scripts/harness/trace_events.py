"""Refinement of the acts reported by a fixed world (Koan.Core.Event and Koan.Act).

An observable `asm` block's event is answered with typed results and
actions, or with a fault, `{"ub": REASON}` (#52).

Pointers in acts already name world handles. A reply is fixed even when
its event's arguments or observed units become more defined.
"""

import re

from value_text import FLOAT_ALIASES, bits_of, float_format, is_value, pointer_memory

NAT = r"(?:0|[1-9][0-9]*)"
INT = r"(?:0|-?[1-9][0-9]*)"
POINTER = re.compile(rf"ptr\((?:none|{NAT}), {INT}\)")
UNIT = re.compile(
    rf"0x(?:0|[1-9a-f][0-9a-f]*)|frag\({NAT},(?:none|{NAT}),{INT},{NAT}\)"
)


def natural(x) -> bool:
    return type(x) is int and x >= 0


def pointer(x) -> bool:
    return isinstance(x, str) and (x == "poison" or POINTER.fullmatch(x) is not None)


def unit(x) -> bool:
    return isinstance(x, str) and (x == "poison" or UNIT.fullmatch(x) is not None)


def sequence(xs, valid) -> bool:
    return isinstance(xs, list) and all(valid(x) for x in xs)


def typed(v) -> bool:
    if not isinstance(v, dict) or set(v) != {"type", "value"}:
        return False
    ty, x = v["type"], v["value"]
    if not isinstance(ty, str) or not isinstance(x, str):
        return False
    # Each separate field of a core type fits in 24 bits. Its canonical
    # spelling is short, even for the widest valid core integer or float.
    if len(ty) > len("float(16777215, 16777215)"):
        return False
    mem = pointer_memory(ty)
    if mem is not None:
        return (
            mem < 2**24 and ty == ("ptr" if mem == 0 else f"ptr({mem})") and pointer(x)
        )
    bits = bits_of(ty)
    if bits is None or bits[0] >= 2**24:
        return False
    fmt = float_format(ty)
    if fmt is not None:
        canonical = next(
            (name for name, f in FLOAT_ALIASES.items() if f == fmt),
            f"float({fmt[0]}, {fmt[1]})",
        )
        if fmt[0] < 2 or fmt[1] < 1 or ty != canonical:
            return False
    return x == "poison" or is_value(x, ty)


def action(a) -> bool:
    if not isinstance(a, dict):
        return False
    if a.get("kind") == "store":
        return (
            set(a) == {"kind", "handle", "offset", "units"}
            and natural(a["handle"])
            and natural(a["offset"])
            and sequence(a["units"], unit)
        )
    if a.get("kind") == "free":
        return set(a) == {"kind", "handle"} and natural(a["handle"])
    if a.get("kind") == "alloc":
        return (
            set(a) == {"kind", "memory", "size", "align"}
            and all(natural(a[k]) for k in ("memory", "size", "align"))
            and a["align"] > 0
            and a["align"] & (a["align"] - 1) == 0
        )
    return False


def seen(xs):
    return sequence(xs, lambda row: sequence(row, unit))


def call_event(e):
    return (
        isinstance(e, dict)
        and set(e) == {"kind", "callee", "args", "seen"}
        and e["kind"] == "call"
        and isinstance(e["callee"], str)
        and sequence(e["args"], typed)
        and seen(e["seen"])
    )


def answer(r):
    return (
        isinstance(r, dict)
        and set(r) == {"values", "actions"}
        and sequence(r["values"], typed)
        and sequence(r["actions"], action)
    )


def volatile(e, r):
    if not natural(e.get("memory")) or not pointer(e.get("location")) or r["actions"]:
        return False
    if e.get("kind") == "volatile-load":
        return (
            set(e) == {"kind", "memory", "location", "type"}
            and len(r["values"]) == 1
            and e["type"] == r["values"][0]["type"]
        )
    return (
        e.get("kind") == "volatile-store"
        and set(e) == {"kind", "memory", "location", "value"}
        and typed(e["value"])
        and not r["values"]
    )


ASM_FIELDS = {
    "kind",
    "target",
    "template",
    "constraints",
    "clobbers",
    "effects",
    "results",
    "args",
    "reads",
}


def read(r) -> bool:
    return (
        isinstance(r, dict)
        and set(r) == {"handle", "units"}
        and natural(r["handle"])
        and sequence(r["units"], unit)
    )


def asm_event(e) -> bool:
    """An observable `asm` block's request (KoanRef.asmRequestJson)."""
    return (
        isinstance(e, dict)
        and set(e) == ASM_FIELDS
        and e["kind"] == "asm"
        and all(
            isinstance(e[k], str)
            for k in ("target", "template", "constraints", "effects")
        )
        and sequence(e["clobbers"], lambda c: isinstance(c, str))
        and sequence(e["results"], lambda t: isinstance(t, str))
        and sequence(e["args"], typed)
        and sequence(e["reads"], read)
    )


def fault(r) -> bool:
    return isinstance(r, dict) and set(r) == {"ub"}


def asm_answer(e, r) -> bool:
    """A block's answer: its typed results and actions, or a fault of a
    block that declares `may_ub`."""
    if fault(r):
        return isinstance(r["ub"], str) and "may_ub" in e["effects"]
    return answer(r) and [v["type"] for v in r["values"]] == e["results"]


def callback(c):
    if not isinstance(c, dict) or set(c) - {
        "callee",
        "args",
        "actions",
        "trace",
        "returned",
    }:
        return False
    if not (
        isinstance(c.get("callee"), str)
        and sequence(c.get("args"), typed)
        and sequence(c.get("actions"), action)
        and isinstance(c.get("trace"), list)
    ):
        return False
    if "returned" not in c:
        return True
    r = c["returned"]
    return (
        isinstance(r, dict)
        and set(r) == {"values", "seen"}
        and sequence(r["values"], typed)
        and seen(r["seen"])
    )


def phases(trace, partial):
    """Expand nested observations into the responses seen by the fixed world.
    A suspended callback can occur only at the end of a partial path."""
    pending = []

    def add_acts(acts, may_suspend):
        for i in reversed(range(len(acts))):
            pending.append(("act", acts[i], may_suspend and i == len(acts) - 1))

    add_acts(trace, partial)
    while pending:
        kind, data, extra = pending.pop()
        if kind == "phase":
            yield data, extra
            continue
        if kind == "list":
            add_acts(data, extra)
            continue
        if not isinstance(data, dict) or not isinstance(data.get("event"), dict):
            raise TypeError("malformed trace event")
        e = data["event"]
        if "callbacks" not in data:
            if set(data) != {"event", "answer"}:
                raise ValueError("malformed trace answer")
            if asm_event(e):
                if not asm_answer(e, data["answer"]):
                    raise ValueError("malformed trace answer")
                yield e, ("answer", data["answer"])
                continue
            if not answer(data["answer"]):
                raise ValueError("malformed trace answer")
            if not (call_event(e) or volatile(e, data["answer"])):
                raise ValueError("unknown or malformed event")
            yield e, ("answer", data["answer"])
            continue
        calls = data["callbacks"]
        if (
            set(data) - {"event", "callbacks", "answer"}
            or not call_event(e)
            or not isinstance(calls, list)
            or not calls
        ):
            raise ValueError("malformed enclosing callback event")
        items = []
        for i, c in enumerate(calls):
            if not callback(c):
                raise ValueError("malformed callback")
            request = {key: c[key] for key in ("callee", "args", "actions")}
            items.append(("phase", e, ("callback", request)))
            suspended = "returned" not in c
            items.append(("list", c["trace"], suspended and extra))
            if suspended:
                if not extra or i + 1 != len(calls) or "answer" in data:
                    raise ValueError("unfinished callback has a later response")
                break
            e = {"kind": "callback-return", **c["returned"]}
        else:
            if "answer" not in data or not answer(data["answer"]):
                raise ValueError("a completed callback has no final response")
            items.append(("phase", e, ("answer", data["answer"])))
        pending.extend(reversed(items))


def valid_trace(trace, *, partial=False) -> bool:
    """A fault ends its path, so it can only be the last response of a
    trace that does not return."""
    if not isinstance(trace, list):
        return False
    try:
        responses = [r for _, r in phases(trace, partial)]
    except (TypeError, ValueError):
        return False
    return not any(
        fault(r[1]) and (not partial or i + 1 != len(responses))
        for i, r in enumerate(responses)
    )


def act(a) -> bool:
    """One act of a trace, well formed on its own: a fault is one too."""
    try:
        for _ in phases([a], False):
            pass
    except (TypeError, ValueError):
        return False
    return True


def allows(source, target) -> bool:
    return source == "poison" or source == target


def value_refines(source, target) -> bool:
    return source["type"] == target["type"] and allows(source["value"], target["value"])


def list_refines(xs, ys, relation) -> bool:
    return len(xs) == len(ys) and all(relation(x, y) for x, y in zip(xs, ys))


def event_refines(source, target) -> bool:
    if source["kind"] != target["kind"]:
        return False
    if source["kind"] == "callback-return":
        return list_refines(
            source["values"], target["values"], value_refines
        ) and list_refines(
            source["seen"], target["seen"], lambda x, y: list_refines(x, y, allows)
        )
    if source["kind"] == "call":
        return (
            source["callee"] == target["callee"]
            and list_refines(source["args"], target["args"], value_refines)
            and list_refines(
                source["seen"], target["seen"], lambda x, y: list_refines(x, y, allows)
            )
        )
    if source["kind"] == "asm":
        same = ASM_FIELDS - {"args", "reads"}
        return (
            all(source[k] == target[k] for k in same)
            and list_refines(source["args"], target["args"], value_refines)
            and list_refines(
                source["reads"],
                target["reads"],
                lambda x, y: (
                    x["handle"] == y["handle"]
                    and list_refines(x["units"], y["units"], allows)
                ),
            )
        )
    if source["memory"] != target["memory"] or not allows(
        source["location"], target["location"]
    ):
        return False
    if source["kind"] == "volatile-load":
        return source["type"] == target["type"]
    return value_refines(source["value"], target["value"])


def difference(source, target, *, prefix=False) -> str | None:
    """Compare each event and fixed response, including the prefix inside a callback."""
    target_phases = phases(target, partial=prefix)
    try:
        for i, (e, r) in enumerate(phases(source, partial=prefix), 1):
            t = next(target_phases, None)
            if t is None:
                return f"trace ends before event {i}"
            if not event_refines(e, t[0]):
                return f"trace event {i} differs: expected {e}, got {t[0]}"
            if r != t[1]:
                return f"trace answer {i} differs from the scripted answer"
        if not prefix and next(target_phases, None) is not None:
            return "the target trace has additional events"
    except (TypeError, ValueError) as exc:
        return str(exc)
    return None
