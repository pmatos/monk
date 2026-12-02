"""The second dialect in tree, `gpu`: a GPU kernel language
(ADR-2026-11-09-1545; `lean/Koan/Gpu/`). The port of funk's
`dialects/gpu.rs`.

A host module holds a nested device module whose dialect set names `gpu`,
and the kernels are that module's functions. Each op asks the work-item that
runs it one question in one dimension of the grid, and gives the answer as an
`i32`:

- `%i: i32 = gpu.work_item_id gpu.x`, its id within its work-group;
- `%g: i32 = gpu.work_group_id gpu.x`, its work-group's id;
- `%s: i32 = gpu.work_group_size gpu.x`, the size of a work-group;
- `%n: i32 = gpu.num_work_groups gpu.x`, the number of work-groups.

The dimension, `gpu.x`, `gpu.y` or `gpu.z`, is the dialect's own attribute.
A question decodes from one dimension, no operand and one integer result of
any width; any other shape is a parse error, as `Op.decode` in
`lean/Koan/Gpu/Text.lean` says. Validation asks for an `i32` (`Op.Valid` in
`lean/Koan/Gpu/Validation.lean`). Every question is pure
(`lean/Koan/Gpu/Effects.lean`).

`%p: ptr(3) = gpu.work_group_alloca i32 64` allocates in work-group memory,
any memory of the host's data layout (the human's ruling of 2026-11-16 on
pmatos/funk#212): it is written, validated and declares its effects as `alloca` does,
without the kind, since its allocation lives for the whole run of the kernel
(`Gpu.allocRule` in `lean/Koan/Gpu/Semantics.lean`). The dialect has no
types of its own and no lowering to core or native backend: it is terminal
(ADR-2026-11-09-1544).
"""

from monk_ir.dialects.core.alloc_shape import (
    check_work_group_shape,
    shape_attr_types,
    shape_decodes,
)
from monk_ir.dialects.core.alloca import allocation_effects
from monk_ir.dialects.core.alloca import memory as allocation_memory
from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import int_width
from monk_ir.effects import Effects
from monk_ir.ir.attr import WORD, Attr, Type
from monk_ir.registry.registry import CORE, Dialect
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes

comptime NAME = "gpu"
"""The dialect's name."""

comptime WORK_GROUP_ALLOCA = "gpu.work_group_alloca"
"""The op that allocates in work-group memory (`Gpu.allocName`)."""


def queries() -> List[String]:
    """The dialect's questions, by name."""
    return [
        "gpu.work_item_id",
        "gpu.work_group_id",
        "gpu.work_group_size",
        "gpu.num_work_groups",
    ]


def dimensions() -> List[String]:
    """The words of the three dimensions."""
    return ["gpu.x", "gpu.y", "gpu.z"]


def decode_query(name: String, op: OpTypes) raises -> OpShape:
    """One op of the dialect, by its name: one dimension, no operand and one
    integer result."""
    var dimension = (
        len(op.attrs) == 1
        and op.attrs[0].kind() == WORD
        and op.attrs[0].text() in dimensions()
    )
    if not dimension:
        raise Error(String(name, " takes one dimension, gpu.x, gpu.y or gpu.z"))
    if (
        len(op.operands) == 0
        and len(op.results) == 1
        and int_width(op.results[0])
    ):
        return OpShape()
    raise Error(String(name, " takes no operand and gives one integer"))


def check_query(name: String, cx: OpContext, op: OpTypes) raises:
    """A question gives an `i32`."""
    if len(op.results) == 1:
        var w = int_width(op.results[0])
        if w and w.value() == 32:
            return
    raise Error(String(name, " gives an i32"))


def query_effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Gpu.Effects`): an id or a size is fixed for the whole run of a
    work-item."""
    return Effects.pure()


def query(var name: String) -> OpSpec:
    """One op of the dialect, by its name."""
    return OpSpec(name^, decode_query, query_effects).with_check(check_query)


def decode_alloca(name: String, op: OpTypes) raises -> OpShape:
    """`%p: ptr(3) = gpu.work_group_alloca i32 4 align(4)`."""
    if not allocation_memory(op):
        raise Error(
            String(
                WORK_GROUP_ALLOCA,
                " takes no operands and defines a pointer, not ",
                type_list(op.operands),
                " -> ",
                type_list(op.results),
            )
        )
    if not shape_decodes(op.attrs):
        raise Error(
            String(
                WORK_GROUP_ALLOCA,
                " takes a type, a count that is not negative and not 1, and",
                " align(A), in that order, the last two when given",
            )
        )
    return OpShape()


def check_alloca(name: String, cx: OpContext, op: OpTypes) raises:
    """The rules of `alloca`'s shape."""
    check_work_group_shape(WORK_GROUP_ALLOCA, op.attrs)


def alloca_attr_types(name: String, attrs: List[Attr]) -> List[Type]:
    """The type it allocates values of, when that is a valid pointer type
    (`Gpu.Op.attrTypes`)."""
    return shape_attr_types(attrs)


def alloca_effects(name: String, op: OpTypes) -> Effects:
    """Allocates in its memory (`Gpu.Op.effects`)."""
    return allocation_effects(op)


def work_group_alloca() -> OpSpec:
    """`gpu.work_group_alloca`: allocates in its memory."""
    return (
        OpSpec(WORK_GROUP_ALLOCA, decode_alloca, alloca_effects)
        .with_check(check_alloca)
        .with_attr_types(alloca_attr_types)
    )


def dialect() -> Dialect:
    """The dialect, ready to register beside the core."""
    var d = Dialect(NAME).depends_on(CORE)
    for name in queries():
        d = d^.op(query(name))
    return d^.op(work_group_alloca())
