"""Fills: `memset` (`decodeMemSet` in `lean/Koan/Core/MemSetText.lean`,
`memSetRule` in `lean/Koan/Core/MemSet.lean`, its rule in `Op.Valid` and
`Op.unitWidths` in `lean/Koan/Core/Validation.lean`; pmatos/funk#234,
ADR-2026-11-18-2131). The port of funk's `dialects/core/memset.rs`.

`memset ORDERING %d, %v, %n` writes `%n` copies of the unit `%v` through
the pointer `%d` of `ptr<N>`, where `%v` is an integer and `%n` an
integer of any width read as unsigned, and gives no result. The one
attribute is the ordering; there is no `align(A)`, since each access is
aligned to one unit. An alignment and any other shape do not decode. It
is an `Access` that takes no alignment, and it asks that the data
layout give memory `N` units as wide as `%v`
(`OpSpec.unit_widths`), which the verifier checks with the rules of
the layout.

Validation accepts only the ordering `nonatomic`. The op writes memory
`N` and may be UB: on a poison pointer and an access out of bounds, to a
freed allocation or without provenance, unless the length is 0, which
does nothing (the human's ruling of 2026-11-18 on pmatos/funk#234). It gives no
result, so it makes no poison.
"""

from monk_ir.dialects.core.access import Access
from monk_ir.dialects.core.types import INT_KIND, PTR_KIND, core_type
from monk_ir.effects import Effects, MemSet as Memories
from monk_ir.registry.spec import (
    OpContext,
    OpShape,
    OpSpec,
    OpTypes,
    WidthPairs,
)


def shape(op: OpTypes) -> Optional[Tuple[UInt32, UInt32]]:
    """The memory of the op's pointer and the width of its value, when it takes
    a pointer and then two integers, and has no result."""
    if len(op.operands) != 3 or len(op.results) != 0:
        return None
    var d = core_type(op.operands[0])
    var v = core_type(op.operands[1])
    var l = core_type(op.operands[2])
    if not d or not v or not l:
        return None
    if (
        d.value().kind != PTR_KIND
        or v.value().kind != INT_KIND
        or l.value().kind != INT_KIND
    ):
        return None
    return (d.value().a, v.value().a)


def effects(memory: Memories) -> Effects:
    """Writes its memory, and may be UB (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.writes = memory.copy()
    e.may_ub = True
    return e^


def memory(op: OpTypes) -> Optional[UInt32]:
    """The memory of the op's pointer, when it has the shape of a fill."""
    var s = shape(op)
    if not s:
        return None
    return s.value()[0]


def memset_access() -> Access:
    """The `Access` of `memset`, which takes no alignment."""
    return Access(
        "memset",
        "a pointer and then two integers, and defines nothing",
        memory,
        effects,
        False,
    )


def decode_memset(name: String, op: OpTypes) raises -> OpShape:
    """Decodes `memset` as its `Access` does."""
    return memset_access().decode(op)


def check_memset(name: String, cx: OpContext, op: OpTypes) raises:
    """Checks `memset` as its `Access` does."""
    memset_access().check(cx, op)


def memset_effects(name: String, op: OpTypes) -> Effects:
    """The effects of `memset`, as its `Access` gives them."""
    return memset_access().effects(op)


def unit_widths(name: String, op: OpTypes) -> WidthPairs:
    """The memory of the fill's pointer, with the width of its value."""
    var out = WidthPairs()
    var s = shape(op)
    if s:
        out.append(s.value())
    return out^


def memset() -> OpSpec:
    """`memset nonatomic %d, %v, %n`: the `Access` of a fill, which asks the
    width of its memory's units."""
    return (
        OpSpec("memset", decode_memset, memset_effects)
        .with_check(check_memset)
        .with_unit_widths(unit_widths)
    )
