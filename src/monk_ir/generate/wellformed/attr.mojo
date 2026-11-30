"""Attributes of any kind that the text writes and reads back: strings,
words, numbers, float literals, symbols and applied words, nested. The port
of funk's `generate/wellformed/attr.rs`.
"""

from monk_ir.dialects.core.float_text import spell_float
from monk_ir.generate.draw import Widths, constant, name, string, symbol, width
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr


def float_lit(mut rng: Rng) -> Attr:
    """A float literal: the spelling of random bits of a format with
    decimals, or `0x` and up to eight hexadecimal digits, any of them."""
    if rng.below(2) == 0:
        var e = 2 + UInt32(rng.below(14))
        var m = 1 + UInt32(rng.below(48))
        var bits = rng.next_u64() >> UInt64(63 - e - m)
        return Attr.float(spell_float(e, m, UInt128(bits)))
    var hex = "0123456789abcdef".as_bytes()
    var digits = List[Byte]()
    for _ in range(Int(rng.below(8)) + 1):
        digits.append(hex[Int(rng.below(16))])
    return Attr.float(String("0x", String(from_utf8_lossy=digits)))


def attr(mut rng: Rng, depth: UInt32) -> Attr:
    """An attribute of any kind, often a string or an applied word, which
    nests below depth three."""
    var k = rng.below(UInt64(7) if depth < 3 else UInt64(5))
    if k <= 1:
        return Attr.string(string(rng))
    if k == 2:
        return Attr.word(name(rng, True))
    if k == 3:
        if rng.below(2) == 0:
            return float_lit(rng)
        var w = width(rng, Widths.ANY)
        return constant(rng, w)
    if k == 4:
        return Attr.sym(symbol(rng))
    if k == 5:
        return Attr.app(name(rng, True), List[Attr]())
    var args = List[Attr]()
    for _ in range(Int(1 + rng.below(3))):
        args.append(attr(rng, depth + 1))
    return Attr.app(name(rng, True), args)
