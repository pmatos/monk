"""Read the line-oriented world used to generate a native test's C observer."""

import re
from dataclasses import dataclass, field

import float_text
import koantext
from refine import float_format, is_value
from world_stubs import name_bytes

NAT = re.compile(r"[0-9]+")
FRAG = re.compile(r"frag\(([0-9]+),(none|[0-9]+),(-?[0-9]+),([0-9]+)\)")
PTR = re.compile(r"ptr\((none|0|[1-9][0-9]*), (0|-?[1-9][0-9]*)\)")


@dataclass
class Answer:
    words: tuple[str, ...]
    actions: list[dict] = field(default_factory=list)
    callback: str | None = None


def units(text):
    if text == "poison":
        return text
    if re.fullmatch(r"0x[0-9a-f]+", text):
        return hex(int(text, 16))
    m = FRAG.fullmatch(text)
    if m:
        mem, h, off, i = m.groups()
        handle = h if h == "none" else str(int(h))
        return f"frag({int(mem)},{handle},{int(off)},{int(i)})"
    raise ValueError(f"unknown world unit {text!r}")


def read_action(words):
    match words:
        case ["free", h] if NAT.fullmatch(h):
            return {"kind": "free", "handle": int(h)}
        case ["alloc", m, size, k] if all(NAT.fullmatch(n) for n in (m, size, k)):
            if int(k) >= 64:
                raise ValueError("the native address space cannot fit this alignment")
            return {
                "kind": "alloc",
                "memory": int(m),
                "size": int(size),
                "align": 1 << int(k),
            }
        case ["store", h, offset, *rest] if NAT.fullmatch(h) and NAT.fullmatch(offset):
            return {
                "kind": "store",
                "handle": int(h),
                "offset": int(offset),
                "units": [units(u) for u in rest],
            }
    raise ValueError(f"unknown world action {words!r}")


def read(text: str) -> list[Answer]:
    answers = []
    for line, raw in enumerate(text.split("\n"), 1):
        words = re.findall(r"[^ \t\r]+", raw)
        if not words or words[0].startswith("#"):
            continue
        if words[0] in ("answer", "callback"):
            target = None
            if words[0] == "callback":
                tail = raw.lstrip(" \t\r")[len("callback") :].lstrip(" \t\r")
                if not tail.startswith("@"):
                    raise ValueError(
                        f"line {line}: a callback requires a function symbol"
                    )
                kind, end = koantext.sigil(tail, 0, line)
                target = tail[:end]
                invalid_quote = target.startswith('@"') and re.fullmatch(
                    rb"[A-Za-z_][A-Za-z0-9._]*", name_bytes(target)
                )
                if (
                    kind != "symbol"
                    or invalid_quote
                    or (tail[end:] and tail[end] not in " \t\r")
                ):
                    raise ValueError(f"line {line}: invalid callback symbol")
                words = ["callback", *re.findall(r"[^ \t\r]+", tail[end:])]
            vals = []
            it = iter(words[1:])
            for w in it:
                if w.startswith("ptr(") and w.endswith(","):
                    w += " " + next(it, "")
                vals.append(w)
            answers.append(Answer(tuple(vals), callback=target))
        else:
            if not answers:
                raise ValueError(
                    f"line {line}: a world action precedes the first answer"
                )
            try:
                answers[-1].actions.append(read_action(words))
            except ValueError as exc:
                raise ValueError(f"line {line}: {exc}") from exc
    return answers


def scalar_bits(ty: str, word: str) -> int:
    """Supply zero when the scripted reply is poison. Keep its spelling in the trace."""
    if word == "poison":
        return 0
    fmt = float_format(ty)
    if fmt is not None:
        bits = float_text.decode(*fmt, word)
        if bits is not None:
            return bits
    elif is_value(word, ty):
        if ty == "i1":
            return int(word == "true")
        return int(word) % (1 << int(ty[1:]))
    raise ValueError(f"{word!r} is not a world reply of type {ty}")
