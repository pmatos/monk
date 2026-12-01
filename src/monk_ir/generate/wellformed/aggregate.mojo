"""Aggregates' layouts that the text writes and reads back, whether or not
validation accepts them (ADR-2026-11-16-1546): every number from 0 to
`2^64 - 1` decodes, and so does every core integer, float and pointer type
of a field, repeated or not. The port of funk's
`generate/wellformed/aggregate.rs`.
"""

from monk_ir.dialects.core.types import (
    MAX_WIDTH,
    float_aliases,
    float_type,
    int_type,
)
from monk_ir.generate.draw import Widths, pick, symbol, width
from monk_ir.generate.rng import Rng
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Attr, Type


def number(mut rng: Rng) -> UInt64:
    """A number of a layout: 0, the largest, or below 65."""
    var k = rng.below(4)
    if k == 0:
        return 0
    if k == 1:
        return UInt64.max
    return rng.below(65)


def aggregate(mut rng: Rng) -> Aggregate:
    """A layout of any memory, size and alignment, with up to three fields
    of integer, float and pointer types at any offsets, some of them
    repeated."""
    var sym = symbol(rng)
    var memory = number(rng)
    var size = number(rng)
    var align = number(rng)
    var a = Aggregate(sym^, memory, size, align)
    for _ in range(Int(rng.below(4))):
        var k = rng.below(5)
        var ty: Type
        if k == 0:
            ty = Type.word("ptr")
        elif k == 1:
            ty = Type.app("ptr", [Attr.int(Int128(1 + rng.below(3)))])
        elif k == 2 or k == 3:
            ty = any_float(rng)
        else:
            ty = int_type(width(rng, Widths.ANY))
        var count: Optional[UInt64] = None
        if rng.one_in(2):
            count = number(rng)
        var offset = number(rng)
        a = a^.field(offset, ty^, count)
    return a^


def any_float(mut rng: Rng) -> Type:
    """A float type that decodes: a named format, C's `long double`,
    `float(15, 64)`, or `float(e, m)` of any numbers of bits, those that
    validation rejects among them, such as `float(0, 0)`: most often small,
    now and then as wide as the text allows (funk's `float`)."""
    var k = rng.below(5)
    var e: UInt32
    var m: UInt32
    if k == 0:
        var aliases = float_aliases()
        var a = aliases[pick(rng, len(aliases))]
        e = a[1]
        m = a[2]
    elif k == 1:
        e = 15
        m = 64
    elif k == 2:
        e = UInt32(rng.below(3))
        m = UInt32(rng.below(3))
    elif k == 3:
        e = UInt32(rng.below(20))
        m = UInt32(rng.below(120))
    else:
        e = UInt32(rng.below(20))
        m = MAX_WIDTH - 1 - e
    return float_type(e, m)
