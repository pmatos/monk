"""Pointers as integers: `ptr_expose` and `ptr_from_int` (`decodePtrExpose`
and `decodePtrFromInt` in `lean/Koan/Core/PtrIntText.lean`, their rules in
`lean/Koan/Core/PtrInt.lean`, and `Op.addrWidths` in
`lean/Koan/Core/Validation.lean`; pmatos/funk#232, ADR-2026-11-09-1542): the port of
funk's `dialects/core/ptr_int.rs`.

`%a: iW = ptr_expose %p` exposes the pointer `%p` of `ptr<N>` and defines its
address, and `%q: ptr<N> = ptr_from_int %a` turns the integer `%a` back into
a pointer of `ptr<N>`. Neither has attributes, and an integer of any width
decodes: the data layout asks that `W` be the width of memory `N`'s pointers
and that memory `N` be integral (`OpSpec.addr_widths`), which the verifier
checks with the rules of the layout.

Each reads memory `N` and allocates in it: exposing counts as allocating
(the human's ruling of 2026-11-20 on pmatos/funk#232, question B), and so does turning
an integer back into a pointer (the human's ruling of 2026-11-21).
`ptr_expose` may be UB, on a poison pointer and when no address may be
given; `ptr_from_int` never is. On defined operands neither gives poison.

funk's `PtrInt` says which way the op turns: `Expose`, `ptr_expose`, a
pointer into an integer, or `FromInt`, `ptr_from_int`, an integer back into
a pointer. Here the op's name says it.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import INT_KIND, PTR_KIND, core_type
from monk_ir.effects import Effects, MemSet
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes, WidthPairs

comptime EXPOSE = "ptr_expose"
"""`ptr_expose`: a pointer into an integer."""
comptime FROM_INT = "ptr_from_int"
"""`ptr_from_int`: an integer back into a pointer."""


def shape(name: String, op: OpTypes) -> Optional[Tuple[UInt32, UInt32]]:
    """The memory and the integer's width, when the op has its shape."""
    if len(op.operands) != 1 or len(op.results) != 1:
        return None
    var a = core_type(op.operands[0])
    var r = core_type(op.results[0])
    if not a or not r:
        return None
    if (
        name == EXPOSE
        and a.value().kind == PTR_KIND
        and r.value().kind == INT_KIND
    ):
        return (a.value().a, r.value().a)
    if (
        name == FROM_INT
        and a.value().kind == INT_KIND
        and r.value().kind == PTR_KIND
    ):
        return (r.value().a, a.value().a)
    return None


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%a: i64 = ptr_expose %p` and `%q: ptr = ptr_from_int %a`."""
    if len(op.attrs) > 0:
        raise Error(String(name, " takes no attributes"))
    if shape(name, op):
        return OpShape()
    var shown: String
    if name == EXPOSE:
        shown = "a pointer and defines an integer"
    else:
        shown = "an integer and defines a pointer"
    raise Error(
        String(
            name,
            " takes ",
            shown,
            ", not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def effects(name: String, op: OpTypes) -> Effects:
    """Reads and allocates in its memory; `ptr_expose` may be UB
    (`Core.Op.effects`)."""
    var ms = List[String]()
    var s = shape(name, op)
    if s:
        ms.append(String(s.value()[0]))
    var e = Effects.pure()
    e.reads = MemSet.these(ms.copy())
    e.allocates = MemSet.these(ms^)
    e.may_ub = name == EXPOSE
    return e^


def addr_widths(name: String, op: OpTypes) -> WidthPairs:
    """The memory of its pointer, with the width of its integer."""
    var out = WidthPairs()
    var s = shape(name, op)
    if s:
        out.append(s.value())
    return out^


def ptr_expose() -> OpSpec:
    """`ptr_expose`: reads and allocates in its memory, and may be UB."""
    return OpSpec(EXPOSE, decode, effects).with_addr_widths(addr_widths)


def ptr_from_int() -> OpSpec:
    """`ptr_from_int`: reads and allocates in its memory."""
    return OpSpec(FROM_INT, decode, effects).with_addr_widths(addr_widths)
