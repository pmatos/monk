"""Conversions between float formats: `fpext` and `fptrunc` (`decodeFpext`
and `decodeFptrunc` in `lean/Koan/Core/FloatOpText.lean`, `Op.Valid` in
`lean/Koan/Core/Validation.lean`, `convertFloat` in
`lean/Koan/Core/FloatConvert.lean`; ADR-2026-11-09-1549): the port of funk's
`dialects/core/float_convert.rs`.

Each takes one value of a float type `float<e,m>` and defines one value of
another, `float<e',m'>`: the same number, rounded to nearest even when the
target does not hold it. `fpext` never rounds, so it has no attribute;
`fptrunc` rounds, so it carries its rounding mode `round(MODE)`
(ADR-2026-11-11-1801): every mode decodes, and validation accepts only
`round(rne)`, the one mode M1 has (the human's ruling of 2026-11-15 on pmatos/funk#229).
Any two formats decode, and validation says which pairs each takes (the
human's ruling of 2026-11-12 on pmatos/funk#354): `fpext` a target with at least as
many exponent bits and as many mantissa bits as the source, other than the
source itself, so that it holds every value of the source, and `fptrunc`
every other pair of two formats, `bf16` to `f16` and `f16` to `bf16`
included. So every ordered pair of two formats takes exactly one of them.
Each is pure: it is never UB, and it gives poison only for a poison operand.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.rounding import check_rounding, decode_rounding
from monk_ir.dialects.core.types import float_format
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes

comptime Format = Tuple[UInt32, UInt32]
"""A float format `(e, m)`."""


def float_conversions() -> List[String]:
    """The conversions between float formats: `fpext` to a format that holds
    every value of the source, and `fptrunc`, rounding, to any other."""
    return ["fpext", "fptrunc"]


def formats(op: OpTypes) -> Optional[Tuple[Format, Format]]:
    """The formats `(e, m)` and `(e', m')` of an op that takes one value of
    `float<e,m>` and defines one of `float<e',m'>`."""
    if len(op.operands) != 1 or len(op.results) != 1:
        return None
    var x = float_format(op.operands[0])
    var r = float_format(op.results[0])
    if not x or not r:
        return None
    return (x.value(), r.value())


def holds_every_value(source: Format, target: Format) -> Bool:
    """Whether `float<e',m'>` holds every value of `float<e,m>`: it has at
    least as many exponent bits and as many mantissa bits."""
    return source[0] <= target[0] and source[1] <= target[1]


def exact(name: String) -> Bool:
    """Whether the op is `fpext`, which does not round, rather than
    `fptrunc`."""
    return name == "fpext"


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%d: f64 = fpext %f` and `%f: f32 = fptrunc round(rne) %d`."""
    decode_rounding(name, not exact(name), op.attrs)
    if formats(op):
        return OpShape()
    raise Error(
        String(
            name,
            " takes one operand of a float type and defines one value of a",
            " float type, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """The mode `rne` when it rounds, and the pairs of formats each takes
    (`Op.Valid`)."""
    var f = formats(op)
    if not f:
        return
    var source = f.value()[0]
    var target = f.value()[1]
    check_rounding(name, op.attrs)
    var valid: Bool
    var rule: String
    if exact(name):
        var same = source[0] == target[0] and source[1] == target[1]
        valid = not same and holds_every_value(source, target)
        rule = (
            "converts to another format that holds every value of the source,"
            " with at least as many exponent bits and mantissa bits"
        )
    else:
        valid = not holds_every_value(source, target)
        rule = (
            "rounds into a format that cannot hold every value of the source,"
            " with fewer exponent bits or fewer mantissa bits"
        )
    if valid:
        return
    raise Error(
        String(
            name,
            " ",
            rule,
            ", not from ",
            op.operands[0],
            " to ",
            op.results[0],
        )
    )


def effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def convert(var name: String) -> OpSpec:
    """The op `name`: `fpext` or `fptrunc`."""
    return OpSpec(name^, decode, effects).with_check(check)


def fpext() -> OpSpec:
    """`fpext`, to a format that holds every value of the source."""
    return convert("fpext")


def fptrunc() -> OpSpec:
    """`fptrunc`, rounding, to any other format."""
    return convert("fptrunc")
