"""Conversions from floats to integers: `fptosi` and `fptoui`
(`decodeFloatToInt` in `lean/Koan/Core/FloatOpText.lean`, `floatToInt` in
`lean/Koan/Core/FloatToInt.lean`; ADR-2026-11-09-1549): the port of funk's
`dialects/core/float_to_int.rs`.

Each takes one value of a float type `float<e,m>`, of any format, and defines
one value of an integer type `iN`, of any width: the number truncated toward
zero, read as signed by `fptosi` and as unsigned by `fptoui` (the human's
ruling of 2026-11-12 on pmatos/funk#354). Truncation is what the ops mean, so neither
rounds and neither has an attribute: `round(rne)` and every other mode do
not decode. Validation has no rule for these ops beyond their signature. Each
is never UB, and may produce poison: an integer that `iN` does not hold, an
infinity or a NaN gives poison.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.rounding import decode_rounding
from monk_ir.dialects.core.types import float_format, int_width
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def float_to_int_ops() -> List[String]:
    """The conversions from floats to integers: `fptosi` gives a signed
    integer, and `fptoui` an unsigned one."""
    return ["fptosi", "fptoui"]


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%i: i32 = fptosi %f` and `%u: i64 = fptoui %d`."""
    decode_rounding(name, False, op.attrs)
    if (
        len(op.operands) == 1
        and len(op.results) == 1
        and float_format(op.operands[0])
        and int_width(op.results[0])
    ):
        return OpShape()
    raise Error(
        String(
            name,
            " takes one operand of a float type and defines one value of an",
            " integer type, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def effects(name: String, op: OpTypes) -> Effects:
    """May produce poison (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.may_poison = True
    return e^


def float_to_int(var name: String) -> OpSpec:
    """The op `name`: `fptosi` or `fptoui`."""
    return OpSpec(name^, decode, effects)


def fptosi() -> OpSpec:
    """`fptosi`, which gives a signed integer."""
    return float_to_int("fptosi")


def fptoui() -> OpSpec:
    """`fptoui`, which gives an unsigned integer."""
    return float_to_int("fptoui")
