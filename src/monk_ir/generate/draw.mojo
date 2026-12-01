"""The draws that every generator makes: widths, constants, names, symbols,
strings and location tables. The free functions of funk's `generate.rs`,
whose generator of random valid modules is in `valid.mojo`.
"""

from monk_ir.dialects.core.types import MAX_WIDTH
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.int import Integer, Nat
from monk_ir.ir.location import (
    CallSite,
    LocRef,
    LocTable,
    Location,
    SourceRange,
)

comptime ROUND_TRIP_MODULES: UInt64 = 600
"""How many modules, from seed 0, the round-trip checks generate: the Mojo
property tests and the cross-language round trip with Lean."""


@fieldwise_init
struct Widths(Equatable, ImplicitlyCopyable, Movable):
    """The widths that the types of a generated module take."""

    var backend: Bool
    """Whether they are only the widths that the x86-64 backend lowers."""

    comptime ANY = Widths(False)
    """Any width, up to `MAX_WIDTH`."""
    comptime BACKEND = Widths(True)
    """Only the widths that the x86-64 backend lowers, so `monk build`
    accepts the module."""

    def __eq__(self, other: Widths) -> Bool:
        """Whether the two are the same widths."""
        return self.backend == other.backend


def backend_widths() -> List[UInt32]:
    """The widths that the x86-64 backend lowers."""
    return [1, 8, 16, 32, 64, 128]


def pick(mut rng: Rng, n: Int) -> Int:
    """The index of one of `n` items, which must not be 0: funk's
    `Rng::pick`."""
    return Int(rng.below(UInt64(n)))


def saturating_add(a: UInt32, b: UInt32) -> UInt32:
    """`a + b`, or the largest `UInt32` when it does not fit."""
    if a > UInt32.max - b:
        return UInt32.max
    return a + b


def loc_table(mut rng: Rng) -> LocTable:
    """A table of one to eight entries in increasing order of reference, each
    built only from entries before it."""
    var t = LocTable()
    var next: UInt32
    if rng.one_in(8):
        next = UInt32.max - 20
    else:
        next = UInt32(rng.below(3))
    for _ in range(Int(1 + rng.below(8))):
        var earlier = List[LocRef]()
        for e in t.entries:
            earlier.append(e.key)
        var k = rng.below(6)
        var empty = len(earlier) == 0
        var loc: Location
        if k == 0 or (k >= 3 and empty):
            loc = Location.unknown()
        elif k == 1:
            loc = range_loc(rng)
        elif k == 2:
            loc = Location.name(string(rng))
        elif k == 3:
            var callee = earlier[pick(rng, len(earlier))]
            var caller = earlier[pick(rng, len(earlier))]
            loc = Location.call_site(CallSite(callee, caller))
        elif k == 4:
            var refs = List[LocRef]()
            for _ in range(Int(2 + rng.below(3))):
                refs.append(earlier[pick(rng, len(earlier))])
            loc = Location.fused(refs^)
        else:
            loc = Location.derived(earlier[pick(rng, len(earlier))])
        _ = t.insert(LocRef(next), loc^)
        var step = UInt32(1 + rng.below(3))
        if next > UInt32.max - step:
            break
        next += step
    return t^


def number(mut rng: Rng) -> UInt32:
    """A line or a column: small, near the largest, or below 200."""
    var k = rng.below(4)
    if k == 0:
        return UInt32(rng.below(3))
    if k == 1:
        return UInt32.max - UInt32(rng.below(3))
    return UInt32(rng.below(200))


def range_loc(mut rng: Rng) -> Location:
    """A well-formed source range: funk's `range`."""
    var start_line = number(rng)
    if start_line < 1:
        start_line = 1
    var start_col = number(rng)
    var extra: UInt32 = 0
    if not rng.one_in(2):
        extra = number(rng)
    var end_line = saturating_add(start_line, extra)
    var end_col: UInt32
    if end_line > start_line or start_col == 0:
        end_col = number(rng)
    elif rng.one_in(4):
        end_col = 0
    else:
        end_col = saturating_add(start_col, UInt32(rng.below(40)))
    var file = string(rng)
    return Location.range(
        SourceRange(file^, start_line, start_col, end_line, end_col)
    )


def string_parts() -> List[String]:
    """The pieces of a generated string."""
    return [
        "a",
        "sum.c",
        "_",
        "1",
        " ",
        '"',
        "\\",
        "\n",
        "\t",
        "é",
        "\x01",
        "\u202e",
        "\x85",
        "\U000e007f",
    ]


def string(mut rng: Rng) -> String:
    """Any string, often with characters that the text escapes."""
    var parts = string_parts()
    var out = String()
    for _ in range(Int(rng.below(5))):
        out += parts[pick(rng, len(parts))]
    return out^


def symbol(mut rng: Rng) -> String:
    """A symbol: a word, or a name that the text must quote."""
    if rng.one_in(3):
        return string(rng)
    return name(rng, True)


def name(mut rng: Rng, word: Bool) -> String:
    """A name of one or more name characters; a word when `word` is set."""
    var first: List[String] = ["a", "x", "_", "acc", "Z"]
    var rest: List[String] = ["0", "1", ".", "_", "b", "9"]
    var s: String
    if word or rng.one_in(2):
        s = first[pick(rng, len(first))]
    else:
        s = "0"
    for _ in range(Int(rng.below(4))):
        s += rest[pick(rng, len(rest))]
    return s^


def width(mut rng: Rng, widths: Widths) -> UInt32:
    """A width of an integer type, as `widths` allows."""
    if widths == Widths.BACKEND:
        var ws = backend_widths()
        return ws[pick(rng, len(ws))]
    var k = rng.below(10)
    if k <= 1:
        return 1
    if k == 2:
        var ws: List[UInt32] = [8, 16, 32, 64]
        return ws[pick(rng, len(ws))]
    if k == 3:
        return 128
    if k == 4:
        return 127 + UInt32(rng.below(4))
    if k == 5:
        return 1 + UInt32(rng.below(1024))
    if k == 6:
        return MAX_WIDTH - UInt32(rng.below(2))
    return 1 + UInt32(rng.below(70))


def constant(mut rng: Rng, w: UInt32) -> Attr:
    """A constant that fits `iN`, often at a bound."""
    if w == 1:
        return Attr.word("true" if rng.one_in(2) else "false")
    if w > 1024 or (w > 4 and rng.one_in(3)):
        var cap = UInt64((w - 1) // 4)
        if cap < 1:
            cap = 1
        if cap > 30:
            cap = 30
        var digits = 1 + rng.below(cap)
        var s = String()
        for _ in range(Int(digits)):
            s += String(rng.below(10))
        var lead = 0
        var bytes = s.as_bytes()
        while lead < len(bytes) and bytes[lead] == 48:
            lead += 1
        var trimmed = String(s[byte=lead:])
        if trimmed.byte_length() == 0:
            trimmed = "0"
        elif rng.one_in(2):
            trimmed = String("-", trimmed)
        return Attr.integer(Integer.parse(trimmed).value())
    var k = UInt64(w - 1)
    var c = rng.below(4)
    if c == 0:
        return Attr.integer(Integer.from_nat(True, Nat.pow2(k)))
    if c == 1:
        return Attr.integer(Integer.from_nat(False, Nat.ones(k)))
    var high = UInt128(rng.next_u64())
    var low_word = UInt128(rng.next_u64())
    var bits = (high << 64) | low_word
    var low = bits
    if w < 128:
        low = bits & ((UInt128(1) << UInt128(w)) - 1)
    var negative = rng.one_in(2)
    return Attr.integer(Integer.from_nat(negative, Nat.from_u128(low >> 1)))
