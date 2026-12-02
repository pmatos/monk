"""Conversions from integers to floats: `sitofp` and `uitofp`
(`decodeIntToFloat` in `lean/Koan/Core/FloatOpText.lean`, `intToFloat` in
`lean/Koan/Core/FloatOfInt.lean`; ADR-2026-11-09-1549): the port of funk's
`dialects/core/int_to_float.rs`.

Each takes one value of an integer type `iN`, of any width, and defines one
value of a float type `float<e,m>`, of any format: the integer that the
operand holds, read as signed by `sitofp` and as unsigned by `uitofp`,
rounded to nearest even. Each rounds, so it has one attribute, its rounding
mode `round(MODE)`, as the float arithmetic does (ADR-2026-11-11-1801). Every
mode decodes, and validation accepts only `round(rne)`, the one mode M1 has
(the human's ruling of 2026-11-15 on pmatos/funk#229). Each is pure: it is never UB, its
result is never a NaN, and it gives poison only for a poison operand.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.rounding import check_rounding, decode_rounding
from monk_ir.dialects.core.types import float_format, int_width
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def int_to_float_ops() -> List[String]:
    """The conversions from integers to floats: `sitofp` reads its operand as
    signed, and `uitofp` as unsigned."""
    return ["sitofp", "uitofp"]


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%f: f32 = sitofp round(rne) %i` and `%f: f64 = uitofp round(rne)
    %i`."""
    decode_rounding(name, True, op.attrs)
    if (
        len(op.operands) == 1
        and len(op.results) == 1
        and int_width(op.operands[0])
        and float_format(op.results[0])
    ):
        return OpShape()
    raise Error(
        String(
            name,
            " takes one operand of an integer type and defines one value of a",
            " float type, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """The mode `rne` (`Op.Valid`)."""
    check_rounding(name, op.attrs)


def effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def int_to_float(var name: String) -> OpSpec:
    """The op `name`: `sitofp` or `uitofp`."""
    return OpSpec(name^, decode, effects).with_check(check)


def sitofp() -> OpSpec:
    """`sitofp`, which reads its operand as signed."""
    return int_to_float("sitofp")


def uitofp() -> OpSpec:
    """`uitofp`, which reads its operand as unsigned."""
    return int_to_float("uitofp")
