"""Float arithmetic: `fadd`, `fsub`, `fmul`, `fdiv`, `frem`, `fmod`, `fneg`,
`fabs`, `sqrt` and `fma` (`decodeFBin`, `decodeFUnary` and `decodeFma` in
`lean/Koan/Core/FloatOpText.lean`; ADR-2026-11-09-1549): the port of funk's
`dialects/core/float_arith.rs`.

Each op takes values of one float type and defines one value of it: two
operands for `fadd`, `fsub`, `fmul`, `fdiv`, `frem` and `fmod`, one for
`fneg`, `fabs` and `sqrt`, and three for `fma`. Each op that rounds has one
attribute, its rounding mode `round(MODE)`, with MODE one of the `rounding`
module's `rounding_modes`. `frem`, `fmod`, `fneg` and `fabs` do not round,
since their result is exact, and have none (ADR-2026-11-11-1801). So `fadd
%a, %b`, `fadd round(up) %a, %b` and `frem round(rne) %a, %b` do not decode.
Validation accepts only `round(rne)`, round to nearest even: the other modes
are hooks in the format, so `fadd round(rtz) %a, %b` decodes and fails
validation (the human's ruling of 2026-11-15 on pmatos/funk#229). Each may carry the
fast-math flags before its other attributes (the `fast_math` module):
validation rejects the reserved words `contract` and `reassoc`. Without
`nnan` and `ninf` each is pure: it is never UB, a NaN result is a defined
value, and it gives poison only for a poison operand.

funk's `FloatArith` struct carries each op's number of operands and whether
it rounds; here the shared functions look both up by the op's name in
`float_arith_table`, funk's `FLOAT_ARITH_OPS`.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.fast_math import Flags, effects_of
from monk_ir.dialects.core.rounding import check_rounding, decode_rounding
from monk_ir.dialects.core.types import float_format
from monk_ir.effects import Effects
from monk_ir.ir.attr import Type
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def float_arith_table() -> List[Tuple[String, Int, Bool]]:
    """The float ops of arithmetic: each name, its number of operands, and
    whether it rounds, so that it carries a rounding mode."""
    return [
        (String("fadd"), 2, True),
        (String("fsub"), 2, True),
        (String("fmul"), 2, True),
        (String("fdiv"), 2, True),
        (String("frem"), 2, False),
        (String("fmod"), 2, False),
        (String("fneg"), 1, False),
        (String("fabs"), 1, False),
        (String("sqrt"), 1, True),
        (String("fma"), 3, True),
    ]


def op_format(
    n: Int, operands: List[Type], results: List[Type]
) -> Optional[Tuple[UInt32, UInt32]]:
    """The format of an op whose `n` operands and one result are of one
    float type (`floatOpFormat`)."""
    if len(results) != 1:
        return None
    var f = float_format(results[0])
    if not f or len(operands) != n:
        return None
    for t in operands:
        var g = float_format(t)
        if (
            not g
            or g.value()[0] != f.value()[0]
            or g.value()[1] != f.value()[1]
        ):
            return None
    return f


def float_arith(name: String) raises -> Tuple[Int, Bool]:
    """The number of operands of the op `name` of `float_arith_table`, and
    whether it rounds."""
    for op in float_arith_table():
        if op[0] == name:
            return (op[1], op[2])
    raise Error(String(name, " is not a float op of arithmetic"))


def decode(name: String, op: OpTypes) raises -> OpShape:
    """One of `float_arith_table`: `%s: f32 = fadd round(rne) %a, %b`,
    `%n: f32 = fneg %a`, `%f: f64 = fma round(rne) %a, %b, %c`."""
    var shape = float_arith(name)
    var flags = Flags.decode(name, op.attrs)
    try:
        decode_rounding(name, shape[1], flags.rest)
    except e:
        raise Error(flags.after(String(e)))
    if op_format(shape[0], op.operands, op.results):
        return OpShape()
    var what: String
    if shape[0] == 1:
        what = "one operand"
    elif shape[0] == 2:
        what = "two operands"
    else:
        what = "three operands"
    raise Error(
        String(
            name,
            " takes ",
            what,
            " of one float type and defines one value of that type, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """No reserved word among the flags, and the mode `rne` when it rounds
    (`Op.Valid`)."""
    var flags: Flags
    try:
        flags = Flags.decode(name, op.attrs)
    except:
        return
    flags.check(name)
    check_rounding(name, flags.rest)


def effects(name: String, op: OpTypes) -> Effects:
    """Never UB, and a poison result only for a poison operand, or with
    `nnan` or `ninf` (`Core.Op.effects`)."""
    return effects_of(op.attrs)


def float_arith_ops() -> List[OpSpec]:
    """Every op of `float_arith_table`."""
    var out = List[OpSpec]()
    for op in float_arith_table():
        out.append(OpSpec(op[0], decode, effects).with_check(check))
    return out^
