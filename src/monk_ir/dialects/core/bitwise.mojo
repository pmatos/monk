"""Bitwise ops and shifts: `and`, `or`, `xor`, `shl`, `lshr` and `ashr`
(`plainBinOps` and `Op.decode` in `lean/Koan/Core/Text.lean`): the port of
funk's `dialects/core/bitwise.rs`.

Each op takes two `iN` and defines one `iN`, and has no attributes: the
shifts have no flags, so `shl nuw` does not decode, and neither does
`and nsw` or `xor exact`. The second operand of a shift is its amount,
read as unsigned; an amount of `N` or more gives poison, not an error,
so validation has no rule for these ops beyond their signature
(`Op.Valid` in `lean/Koan/Core/Validation.lean`).
"""

from monk_ir.dialects.core.arith import bin_width
from monk_ir.dialects.core.common import type_list
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def bitwise_ops() -> List[String]:
    """The bitwise ops, in the spec's order."""
    return ["and", "or", "xor"]


def shift_ops() -> List[String]:
    """The shifts, in the spec's order."""
    return ["shl", "lshr", "ashr"]


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%r: iN = and %a, %b`, and `or`, `xor`, `shl`, `lshr` and `ashr`
    likewise."""
    if len(op.attrs) > 0:
        raise Error(String(name, " takes no attributes"))
    if bin_width(op.operands, op.results):
        return OpShape()
    raise Error(
        String(
            name,
            " takes two operands of one integer type and defines one value of",
            " that type, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def effects(name: String, op: OpTypes) -> Effects:
    """Pure, but a shift may produce poison, for an amount of `N` or more
    (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.may_poison = name in shift_ops()
    return e^


def bitwise(var name: String) -> OpSpec:
    """The op `name`: `and`, `or`, `xor`, `shl`, `lshr` or `ashr`."""
    return OpSpec(name^, decode, effects)
