"""Bit casts: `bitcast` (`decodeBitcast` in `lean/Koan/Core/FloatOpText.lean`,
`bitcastValue` in `lean/Koan/Core/FloatBitcast.lean`; ADR-2026-11-09-1549):
the port of funk's `dialects/core/bitcast.rs`.

`bitcast` takes one value and defines one value of the same width: from
`float<e,m>` to `iN`, or from `iN` to `float<e,m>`, with `N = 1 + e + m`. The
types say which way it goes, and it has no attributes. A pair of types whose
widths differ, or two floats or two integers, does not decode, so validation
has no rule of its own for it. It is pure: the result has the operand's bits,
a NaN's sign and payload included, and is poison only for a poison operand.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import float_format, int_width
from monk_ir.effects import Effects
from monk_ir.ir.attr import Type
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def same_width(float: Type, int: Type) -> Bool:
    """Whether `float` is `float<e,m>` and `int` is `iN` with
    `N = 1 + e + m`."""
    var f = float_format(float)
    var n = int_width(int)
    if not f or not n:
        return False
    return UInt64(f.value()[0]) + UInt64(f.value()[1]) + 1 == UInt64(n.value())


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%b: i32 = bitcast %f` and `%f: f32 = bitcast %b`."""
    if len(op.attrs) > 0:
        raise Error("bitcast takes no attributes")
    if len(op.operands) == 1 and len(op.results) == 1:
        ref x = op.operands[0]
        ref r = op.results[0]
        if same_width(x, r) or same_width(r, x):
            return OpShape()
    raise Error(
        String(
            "bitcast takes one operand and defines one value, a float type",
            " float<e,m> and an integer type of its width 1 + e + m in either",
            " order, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def bitcast() -> OpSpec:
    """`bitcast`: pure."""
    return OpSpec("bitcast", decode, effects)
