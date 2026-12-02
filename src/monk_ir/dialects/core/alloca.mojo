"""Stack allocation: `alloca` (`decodeAlloca` in
`lean/Koan/Core/AllocaText.lean`, `allocaRule` in
`lean/Koan/Core/Alloca.lean`, its rule in `Op.Valid` in
`lean/Koan/Core/Validation.lean`; ADR-2026-11-14-0915): the port of funk's
`dialects/core/alloca.rs`.

`%p: ptr<N> = alloca KIND TYPE [COUNT] [align(A)]` allocates room for `COUNT`
values of `TYPE` in memory `N`, the memory of its result, and defines the
pointer to the allocation. It has no operands. Its attributes are, in order:
the kind, `stack`, `global` or `heap`; then the shape of the allocation
(`alloc_shape.mojo`): the type, the count when it is not 1, and `align(A)`
when the op gives an alignment. Any other shape does not decode.

Validation accepts only the kind `stack`, a count of at least 1, an
alignment that is a power of two no larger than `LIMIT`, as the data
layout's own alignments are, and a valid integer, pointer or float type; a
pointer type names a memory that the data layout must declare
(`OpSpec.attr_types`). A float takes the units of its bits, as the integer
of its width does (pmatos/funk#264). The count has no bound: an allocation larger than
a machine holds is a resource error at run time. The op is never UB and
never gives poison: it allocates in its memory, and the frame of its call
frees the allocation when the call returns.
"""

from monk_ir.dialects.core.alloc_shape import (
    Shape,
    check_shape_of,
    shape,
    shape_types,
)
from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import PTR_KIND, CoreType, core_type, parse_u32
from monk_ir.effects import Effects, MemSet
from monk_ir.ir.attr import WORD, Attr, Type
from monk_ir.ir.int import Integer
from monk_ir.ir.layout import valid_align
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def alloc_kinds() -> List[String]:
    """The kinds of an allocation, as words (`AllocKind.word`): each one
    decodes, and validation accepts only `stack`."""
    return ["stack", "global", "heap", "function"]


@fieldwise_init
struct Parts(Copyable, Movable):
    """The parts of a decoded `alloca`: its kind, and the shape that
    follows."""

    var kind: String
    """The kind of the allocation."""
    var shape: Shape
    """The shape that follows the kind."""


def parts(attrs: List[Attr]) -> Optional[Parts]:
    """Reads the attributes of `alloca`, or `None` when they do not
    decode."""
    if len(attrs) == 0 or attrs[0].kind() != WORD:
        return None
    var kind = attrs[0].text()
    if kind not in alloc_kinds():
        return None
    var s = shape(List[Attr](attrs[1:]))
    if not s:
        return None
    return Parts(kind^, s.value().copy())


@fieldwise_init
struct Allocated(Copyable, Equatable, Movable):
    """What a valid `alloca` allocates, read from its attributes: the type of
    its values, an integer, a pointer or a float type; its count, written
    when it is not 1; and its alignment, written when the op gives one. A
    backend sizes the allocation from them with its memory's layout
    entry. This is funk's `Allocation`, renamed because monk's unsafe-code
    check rejects the name of Mojo's allocation handle."""

    var element: CoreType
    """The type of the values it has room for."""
    var count: Optional[Integer]
    """The count of values, when it is not 1."""
    var align: Optional[UInt32]
    """The alignment it writes, in units, when it writes one."""


def allocation(attrs: List[Attr]) -> Optional[Allocated]:
    """The allocation of an `alloca` with the attributes `attrs`, or `None`
    unless they decode with the kind `stack`, the one M1 has, and an
    element and an alignment that validation accepts."""
    var p = parts(attrs)
    if not p or p.value().kind != "stack":
        return None
    ref s = p.value().shape
    var element = s.element()
    if not element:
        return None
    var align: Optional[UInt32] = None
    if s.align:
        var a = parse_u32(s.align.value().text)
        if not a or not valid_align(a.value()):
            return None
        align = a
    return Allocated(element.value(), s.count.copy(), align)


def memory(op: OpTypes) -> Optional[UInt32]:
    """The memory of the pointer that an allocation defines, when it has no
    operands and one pointer result."""
    if len(op.operands) != 0 or len(op.results) != 1:
        return None
    var c = core_type(op.results[0])
    if c and c.value().kind == PTR_KIND:
        return c.value().a
    return None


def allocation_effects(op: OpTypes) -> Effects:
    """The effects of an allocation: it allocates in the memory of its
    result (`Core.Op.effects`, `Gpu.Op.effects`)."""
    var e = Effects.pure()
    var n = memory(op)
    if n:
        e.allocates = MemSet.these([String(n.value())])
    return e^


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%p: ptr = alloca stack i32 4 align(4)`."""
    if not memory(op):
        raise Error(
            String(
                "alloca takes no operands and defines a pointer, not ",
                type_list(op.operands),
                " -> ",
                type_list(op.results),
            )
        )
    if not parts(op.attrs):
        raise Error(
            String(
                "alloca takes a kind, a type, a count that is not negative",
                " and not 1, and align(A), in that order, the last two when",
                " given",
            )
        )
    return OpShape()


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """Only the kind `stack`, and the rules of the shape."""
    var p = parts(op.attrs)
    if not p:
        return
    if p.value().kind != "stack":
        raise Error(
            String(
                "alloca allocates on the stack in M1, not as ",
                p.value().kind,
                ": global and heap are hooks",
            )
        )
    check_shape_of("alloca", p.value().shape)


def attr_types(name: String, attrs: List[Attr]) -> List[Type]:
    """The type it allocates values of, when that is a valid pointer type,
    whose memory the data layout must declare (`Core.Op.attrTypes`). An
    integer type names no memory, and a type that is not valid breaks the
    op's own rule."""
    var p = parts(attrs)
    if p:
        return shape_types(p.value().shape)
    return List[Type]()


def effects(name: String, op: OpTypes) -> Effects:
    """Allocates in its memory (`Core.Op.effects`)."""
    return allocation_effects(op)


def alloca() -> OpSpec:
    """`alloca`: allocates in its memory."""
    return (
        OpSpec("alloca", decode, effects)
        .with_check(check)
        .with_attr_types(attr_types)
    )
