"""The pointer offset: `ptradd` (`decodePtrAdd` in `lean/Koan/Core/Text.lean`,
`ptraddValue` in `lean/Koan/Core/Pointer.lean`; pmatos/funk#231): the port of funk's
`dialects/core/pointer.rs`.

`ptradd` takes a pointer of `ptr<N>` and an integer of any width, and
defines a pointer of the same memory: the pointer moved by the integer, read
as signed, in units of the memory `N`. It has no attributes. A result of
another memory, an integer result, or operands of other types do not decode,
so validation has no rule of its own for it. It is pure: it is never UB, and
its result is poison only for a poison operand.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import INT_KIND, PTR_KIND, core_type
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%q: ptr = ptradd %p, %k`."""
    if len(op.attrs) > 0:
        raise Error("ptradd takes no attributes")
    if len(op.operands) == 2 and len(op.results) == 1:
        var p = core_type(op.operands[0])
        var k = core_type(op.operands[1])
        var r = core_type(op.results[0])
        if (
            p
            and k
            and r
            and p.value().kind == PTR_KIND
            and k.value().kind == INT_KIND
            and r.value().kind == PTR_KIND
            and p.value().a == r.value().a
        ):
            return OpShape()
    raise Error(
        String(
            "ptradd takes a pointer and an integer and defines a pointer of",
            " the same memory, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def ptradd() -> OpSpec:
    """`ptradd`: pure."""
    return OpSpec("ptradd", decode, effects)
