"""Constants: `const` and `poison` (`Op.decode` in
`lean/Koan/Core/Text.lean`): the port of funk's `dialects/core/constant.rs`.

`const` has one attribute, its value, no operands and one `iN` or float
result. An `i1` constant is written `true` or `false`. Every other integer
constant is written as its bits read as a two's-complement signed integer, in
decimal, so each bit pattern has one spelling: `const 1` and `const -1` at
`i1` do not decode, and neither does a value that does not fit its type. A
float constant is the one float literal of its bits (ADR-2026-11-11-1438,
`float_text`).

`poison` has no attributes, no operands and one `iN` result, the poison of
its type (ADR-2026-10-29-2006).
"""

from monk_ir.dialects.core.float_text import (
    float_constant as float_text_constant,
)
from monk_ir.dialects.core.types import (
    FLOAT_KIND,
    INT_KIND,
    core_type,
    int_width,
)
from monk_ir.effects import Effects
from monk_ir.ir.attr import FLOAT, INT, WORD, Attr, Type
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def decode_const(name: String, op: OpTypes) raises -> OpShape:
    """`%c: iN = const v`, and `%c: f32 = const v` for every float type."""
    if len(op.operands) > 0:
        raise Error("const takes no operands")
    if len(op.results) != 1:
        raise Error("const defines one value")
    if len(op.attrs) != 1:
        raise Error("const has one attribute, its value")
    ref result = op.results[0]
    ref value = op.attrs[0]
    var c = core_type(result)
    if c and c.value().kind == FLOAT_KIND:
        return float_constant(c.value().a, c.value().b, value, result)
    if not c or c.value().kind != INT_KIND:
        raise Error(
            String(
                "const defines an integer or a float, not a value of type ",
                result,
            )
        )
    var width = c.value().a
    var truth = value.kind() == WORD and (
        value.text() == "true" or value.text() == "false"
    )
    if width == 1 and truth:
        return OpShape()
    if width == 1 and value.kind() == INT:
        raise Error("an i1 constant is written true or false")
    if value.kind() == INT:
        var v = value.as_integer().value().copy()
        if v.fits_signed(width):
            return OpShape()
        raise Error(String("the constant ", v, " does not fit ", result))
    if truth:
        raise Error(
            String(
                value.text(),
                " is an i1 constant, and this const is of type ",
                result,
            )
        )
    raise Error(String("the value of a const is an integer, not ", value))


def const_effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def float_constant(
    e: UInt32, m: UInt32, value: Attr, result: Type
) raises -> OpShape:
    """Checks that `value` is a constant of `float<e,m>`, the type `result`:
    the one float literal of some bits of it."""
    if value.kind() == FLOAT:
        try:
            _ = float_text_constant(e, m, value.text())
        except why:
            raise Error(String(why, ": it is no constant of ", result))
        return OpShape()
    raise Error(
        String(
            "the value of a float const is a float literal, such as 1.0 or",
            " 0x7fc00000, not ",
            value,
        )
    )


def decode_poison(name: String, op: OpTypes) raises -> OpShape:
    """`%p: iN = poison`."""
    if len(op.attrs) > 0:
        raise Error("poison takes no attributes")
    if len(op.operands) > 0:
        raise Error("poison takes no operands")
    if len(op.results) != 1:
        raise Error("poison defines one value")
    if not int_width(op.results[0]):
        raise Error(
            String(
                "poison defines an integer, not a value of type ",
                op.results[0],
            )
        )
    return OpShape()


def poison_effects(name: String, op: OpTypes) -> Effects:
    """May produce poison: it gives poison from no operand
    (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.may_poison = True
    return e^


def const() -> OpSpec:
    """`const`: pure."""
    return OpSpec("const", decode_const, const_effects)


def poison() -> OpSpec:
    """`poison`: may produce poison."""
    return OpSpec("poison", decode_poison, poison_effects)
