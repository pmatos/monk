"""Control flow: `br`, `cond_br`, `ret` and `unreachable`
(`lean/Koan/Core/Ops.lean`, `Op.decode` in `lean/Koan/Core/Text.lean`,
`Op.Valid` in `lean/Koan/Core/Validation.lean`): the port of funk's
`dialects/core/control.rs`.

These are the terminators. `br` jumps to its one successor and `cond_br` to
the first of its two when its `i1` condition is `true`, the second when it
is `false`; each passes the values its successor names to that block's
arguments. Neither takes attributes or defines values, and `br` takes no
operands: the values it passes belong to its successor, which validation
checks against the block it names (`Func.SuccValid`). A successor that names
no block, or passes a value the function does not define, still decodes
(ADR-2026-10-29-2014).

`ret` returns its operands: any number of values of core types, none
included (ADR-2026-10-29-2008). It returns the function's result types, which
validation checks.

`unreachable` has no operands, results, attributes or successors, and
reaching it is immediate UB (ADR-2026-11-09-1548). Its effects are may-UB and
control (ADR-2026-11-09-1541).
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import INT_KIND, core_type
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def control(name: String, op: OpTypes) -> Effects:
    """The effects of `br` and `ret`: control alone (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.control = True
    return e^


def control_ub(name: String, op: OpTypes) -> Effects:
    """The effects of `cond_br` and `unreachable`: control and may-UB
    (`Core.Op.effects`)."""
    var e = control(name, op)
    e.may_ub = True
    return e^


def terminator(successors: Int) -> OpShape:
    """A terminator with `successors` successors."""
    var s = OpShape()
    s.terminator = True
    s.successors = successors
    return s^


def bare(name: String, op: OpTypes) raises:
    """Checks that the terminator `name` has no attributes and defines no
    values."""
    if len(op.attrs) > 0:
        raise Error(String(name, " takes no attributes"))
    if len(op.results) > 0:
        raise Error(String(name, " defines no values"))


def decode_br(name: String, op: OpTypes) raises -> OpShape:
    """`br ^b(%x, %y)`."""
    bare(name, op)
    if len(op.operands) > 0:
        raise Error(
            String(
                "br takes no operands, not ",
                type_list(op.operands),
                ": the values it passes belong to its successor",
            )
        )
    return terminator(1)


def decode_cond_br(name: String, op: OpTypes) raises -> OpShape:
    """`cond_br %c, ^then(%x), ^else(%y)`."""
    bare(name, op)
    if len(op.operands) == 1:
        var c = core_type(op.operands[0])
        if c and c.value().kind == INT_KIND and c.value().a == 1:
            return terminator(2)
    raise Error(
        String(
            "cond_br takes one operand, its i1 condition, not ",
            type_list(op.operands),
        )
    )


def decode_ret(name: String, op: OpTypes) raises -> OpShape:
    """`ret %a, %b`."""
    if len(op.attrs) > 0:
        raise Error("ret takes no attributes")
    if len(op.results) > 0:
        raise Error("ret defines no values")
    for t in op.operands:
        if not core_type(t):
            raise Error(String("ret returns values of core types, not ", t))
    return terminator(0)


def check_ret(name: String, cx: OpContext, op: OpTypes) raises:
    """`ret` returns the function's result types."""
    if op.operands == cx.results:
        return
    raise Error(
        String(
            "ret returns ",
            type_list(op.operands),
            " but the function returns ",
            type_list(cx.results),
        )
    )


def decode_unreachable(name: String, op: OpTypes) raises -> OpShape:
    """`unreachable`."""
    bare(name, op)
    if len(op.operands) > 0:
        raise Error(
            String(
                "unreachable takes no operands, not ", type_list(op.operands)
            )
        )
    return terminator(0)


def br() -> OpSpec:
    """`br`: control."""
    return OpSpec("br", decode_br, control)


def cond_br() -> OpSpec:
    """`cond_br`: control, and may-UB on a poison condition."""
    return OpSpec("cond_br", decode_cond_br, control_ub)


def ret() -> OpSpec:
    """`ret`: control."""
    return OpSpec("ret", decode_ret, control).with_check(check_ret)


def unreachable() -> OpSpec:
    """`unreachable`: control, and may-UB, since reaching it is UB."""
    return OpSpec("unreachable", decode_unreachable, control_ub)
