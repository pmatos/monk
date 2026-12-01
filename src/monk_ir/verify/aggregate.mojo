"""The rule of an aggregate's layout (`Aggregate.Valid` in
`lean/Koan/Validation/Layout.lean`, ADR-2026-11-16-1546), checked as
`Aggregate.problems` in `lean/Koan/Validation/CheckLayout.lean` checks it:
the module has its memory, its alignment is a power of two no larger than
`LIMIT`, its types are valid and name memories of the module, each field is
placed, and no two fields share a unit. The port of funk's
`verify/aggregate.rs`.

A field is placed when its type may be a field, as the registry's
`field_shape` says, its offset is a multiple of its type's alignment, that
alignment is no larger than the layout's, and the field ends within the
layout's size. A repeated field takes its count times one element's units
rounded up to the element's alignment, and a field that takes no units
shares a unit with none. The numbers are `UInt64`, so every one is within
the spec's limit, and the units are counted in `UInt128`, which no count
times an element overflows.
"""

from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.layout import LIMIT, MemLayout, memory, valid_align
from monk_ir.ir.module import Module
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import MemEntries, TypeCheck
from monk_ir.verify.diagnostic import Diagnostic


def check(m: Module, t: Int, reg: Registry, mut out: List[Diagnostic]):
    """Checks each aggregate's layout of the table `t` against the
    module's data layout."""
    for item in m.items_of(t):
        match item:
            case .aggregate(a):
                check_one(a, m.layout, reg, out)
            case _:
                pass


def declared(layout: List[MemLayout], n: UInt64) -> Optional[MemLayout]:
    """The entry of memory `n` (`DataLayout.memory?`), if the module has
    it."""
    if n > UInt64(UInt32.max):
        return None
    return memory(layout, UInt32(n))


def align_ok(a: UInt64) -> Bool:
    """Whether `a` is a power of two no larger than `LIMIT`."""
    return a <= UInt64(UInt32.max) and valid_align(UInt32(a))


def check_one(
    a: Aggregate,
    layout: List[MemLayout],
    reg: Registry,
    mut out: List[Diagnostic],
):
    """Checks one aggregate's layout."""
    if not declared(layout, a.memory):
        out.append(
            Diagnostic.at_func(
                a.name,
                String(
                    "the layout describes memory ",
                    a.memory,
                    ", which the data layout does not declare",
                ),
            )
        )
    if not align_ok(a.align):
        out.append(
            Diagnostic.at_func(
                a.name,
                String(
                    "the layout is aligned to ",
                    a.align,
                    " units: an alignment is a power of two no larger than ",
                    LIMIT,
                ),
            )
        )
    var tys = a.types()
    for t in tys:
        if reg.check_type(t) != TypeCheck.valid():
            out.append(
                Diagnostic.at_func(a.name, "a type of the layout is not valid")
            )
            break
    for t in tys:
        var n = reg.type_memory(t)
        if n and not memory(layout, n.value()):
            out.append(
                Diagnostic.at_func(
                    a.name,
                    String(
                        "a type names memory ",
                        n.value(),
                        ", which the data layout does not declare",
                    ),
                )
            )
            break
    var entries = MemEntries(layout.copy())
    var starts = List[UInt128]()
    var ends = List[UInt128]()
    for f in a.fields:
        var field = String("the field at offset ", f.offset)
        var shape = reg.field_shape(f.ty, entries, a.memory)
        if not shape:
            out.append(
                Diagnostic.at_func(
                    a.name,
                    String(
                        field,
                        (
                            " has a type that may not be a field: an integer, a"
                            " float or a pointer"
                        ),
                    ),
                )
            )
            continue
        var u = shape.value()[0]
        var align = shape.value()[1]
        var offset = UInt128(f.offset)
        var units = f.extent(u, align)
        var placed = offset == 0 if align == 0 else offset % align == 0
        if not placed:
            out.append(
                Diagnostic.at_func(
                    a.name,
                    String(
                        field,
                        " is not a multiple of its type's alignment, ",
                        align,
                    ),
                )
            )
        if align > UInt128(a.align):
            out.append(
                Diagnostic.at_func(
                    a.name,
                    String(
                        field,
                        " has a type aligned to ",
                        align,
                        " units, more than the layout's ",
                        a.align,
                    ),
                )
            )
        if offset + units > UInt128(a.size):
            out.append(
                Diagnostic.at_func(
                    a.name,
                    String(field, " ends past the layout's size, ", a.size),
                )
            )
        if units > 0:
            starts.append(offset)
            ends.append(offset + units)
    if overlap(starts, ends):
        out.append(
            Diagnostic.at_func(a.name, "two fields of the layout share a unit")
        )


def overlap(starts: List[UInt128], ends: List[UInt128]) -> Bool:
    """Whether two of the spans `[starts[i], ends[i])`, none empty, share a
    unit: sorted by start, a span starts before the one before it ends."""
    var order = List[Int]()
    for i in range(len(starts)):
        order.append(i)
    # A merge sort by start, kept on the heap, so any count of fields sorts
    # in n log n.
    var width = 1
    var n = len(order)
    var buf = order.copy()
    while width < n:
        var lo = 0
        while lo < n:
            var mid = min(lo + width, n)
            var hi = min(lo + 2 * width, n)
            var i = lo
            var j = mid
            var k = lo
            while i < mid and j < hi:
                if starts[order[j]] < starts[order[i]]:
                    buf[k] = order[j]
                    j += 1
                else:
                    buf[k] = order[i]
                    i += 1
                k += 1
            while i < mid:
                buf[k] = order[i]
                i += 1
                k += 1
            while j < hi:
                buf[k] = order[j]
                j += 1
                k += 1
            lo = hi
        order = buf.copy()
        width *= 2
    var reach: UInt128 = 0
    for k in range(len(order)):
        var s = order[k]
        if k > 0 and starts[s] < reach:
            return True
        reach = max(reach, ends[s])
    return False
