"""The memories of a generated valid module (#97): its data layout, which
declares the memories that its pointers name, and its aggregates' layouts,
which `fieldaddr` names (`pointers.mojo`).

A layout declares nothing in one module of three, so every pointer is of
memory 0 with its default entry. Otherwise it declares one to three memories,
each once: memory 0 itself, with an entry of its own, small memories and the
largest, `MAX_MEMORY`. Each entry is one that validation accepts
(`DataLayout.Valid`, ADR-2026-11-12-1821): units and pointers of any width
that an integer takes, little-endian, an alignment that is a power of two
no larger than `LIMIT` or none, and integral or not. A unit as wide as
`MAX_WIDTH` is drawn as often as an integer type of that width is, so a
`memset` there writes values of that width.

Each aggregate's layout is valid too (`Aggregate.Valid`,
ADR-2026-11-16-1546): it describes a memory that the layout declares, and
its fields, of integer, pointer and float types, are placed at multiples of
their alignment, one after another with gaps or none, repeated or not, with
counts of 0 and 1 among them, so no two share a unit. Its alignment is a
power of two no smaller than any field's, and its size reaches past the
last field or ends with it. A field is placed by `field_shape`, the core
dialect's rule, which Lean's `Core.Ty.fieldShape` states.
"""

from monk_ir.dialects.core.types import (
    MAX_MEMORY,
    field_shape,
    float_aliases,
    float_type,
    int_type,
    ptr_type,
)
from monk_ir.generate.draw import Widths, pick, symbol, width
from monk_ir.generate.rng import Rng
from monk_ir.ir.aggregate import Aggregate, Field
from monk_ir.ir.attr import Type
from monk_ir.ir.layout import LITTLE, MemLayout
from monk_ir.registry.spec import MemEntries

comptime MAX_ALIGN: UInt64 = 1 << 23
"""The largest alignment that validation accepts: the largest power of two
no larger than `LIMIT`."""


def memory_number(mut rng: Rng) -> UInt32:
    """The number of a memory that an entry declares: 0, a small one, or
    `MAX_MEMORY`."""
    var k = rng.below(6)
    if k == 0:
        return 0
    if k == 1:
        return MAX_MEMORY
    return 1 + UInt32(rng.below(4))


def layout(mut rng: Rng) -> List[MemLayout]:
    """A valid data layout: none in one draw of three, otherwise one to
    three entries, each of a memory that no other entry declares."""
    var out = List[MemLayout]()
    if rng.one_in(3):
        return out^
    for _ in range(Int(1 + rng.below(3))):
        var mem = memory_number(rng)
        var unit = width(rng, Widths.ANY)
        var pointer = width(rng, Widths.ANY)
        var align: Optional[UInt32] = None
        if rng.one_in(3):
            align = UInt32(1) << UInt32(rng.below(24))
        var non_integral = rng.one_in(3)
        var taken = False
        for e in out:
            taken = taken or e.mem == mem
        if not taken:
            out.append(
                MemLayout(mem, unit, pointer, LITTLE, align, non_integral)
            )
    return out^


def memories(layout: List[MemLayout]) -> List[UInt32]:
    """The memories that a pointer may name: memory 0, then each that the
    layout declares."""
    var out: List[UInt32] = [0]
    for e in layout:
        if e.mem != 0:
            out.append(e.mem)
    return out^


def scalar(mut rng: Rng, mems: List[UInt32]) -> Type:
    """A type that a field or an allocation may hold: an integer of any
    width three times in five, a pointer of one of `mems`, or a named float
    format."""
    var k = rng.below(5)
    if k == 3:
        return ptr_type(mems[pick(rng, len(mems))])
    if k == 4:
        var fs = float_aliases()
        var f = fs[pick(rng, len(fs))]
        return float_type(f[1], f[2])
    return int_type(width(rng, Widths.ANY))


def round_up(n: UInt64, a: UInt64) -> UInt64:
    """`n` rounded up to a multiple of `a`, which is a power of two."""
    return (n + a - 1) & ~(a - 1)


def aggregate(
    mut rng: Rng, var name: String, layout: List[MemLayout]
) -> Aggregate:
    """A valid aggregate's layout `name`, of zero to three fields in a
    memory that `layout` declares."""
    var mems = memories(layout)
    var mem = mems[pick(rng, len(mems))]
    var entries = MemEntries(layout.copy())
    var fields = List[Field]()
    var end: UInt64 = 0
    var align: UInt64 = 1
    var count = Int(rng.below(4)) if rng.one_in(6) else 1 + Int(rng.below(3))
    for _ in range(count):
        var ty = scalar(rng, mems)
        var shape = field_shape(ty, entries, UInt64(mem))
        if not shape or shape.value()[1] > UInt128(MAX_ALIGN):
            # A field of tens of thousands of units can need more alignment
            # than any layout may have; a byte needs none.
            ty = int_type(8)
            shape = field_shape(ty, entries, UInt64(mem))
        var u = shape.value()[0]
        var a = UInt64(shape.value()[1])
        var offset = round_up(end, a)
        if rng.one_in(3):
            offset += a * rng.below(3)
        var repeat: Optional[UInt64] = None
        if rng.one_in(3):
            repeat = rng.below(5)
        var f = Field(offset, ty^, repeat)
        end = offset + UInt64(f.extent(u, UInt128(a)))
        align = max(align, a)
        fields.append(f^)
    if rng.one_in(3):
        align = min(align << UInt64(rng.below(3)), MAX_ALIGN)
    var size = end
    if rng.one_in(3):
        size += rng.below(4)
    var agg = Aggregate(name^, UInt64(mem), size, align)
    agg.fields = fields^
    return agg^


def aggregates(
    mut rng: Rng, layout: List[MemLayout], mut taken: List[String]
) -> List[Aggregate]:
    """Zero to two valid aggregates' layouts, each under a symbol that is
    not in `taken`, which now holds it."""
    var out = List[Aggregate]()
    for _ in range(Int(rng.below(3))):
        var s = symbol(rng)
        while s in taken:
            s = symbol(rng)
        taken.append(s)
        out.append(aggregate(rng, s^, layout))
    return out^
