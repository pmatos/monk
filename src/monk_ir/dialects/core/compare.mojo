"""Comparison and selection: `icmp`, `fcmp` and `select` (`Op.decode` in
`lean/Koan/Core/Text.lean`): the port of funk's `dialects/core/compare.rs`.

`icmp` has one attribute, its predicate, written as LLVM writes it: `%lt: i1 =
icmp slt %a, %b`. It takes two `iN` and defines one `i1`. So `icmp %a, %b`,
`icmp slt sgt`, `icmp lt`, `icmp slt nsw` and the old spelling `icmp.slt`,
which names no op, do not decode. `select` takes an `i1` condition and two
`iN` and defines one `iN`, with no attributes. `fcmp` has one attribute, one
of `float_predicates`, and takes two values of one float type and defines one
`i1`: `%lt: i1 = fcmp olt %a, %b` (ADR-2026-11-09-1549); before it, `fcmp`
may carry the fast-math flags (the `fast_math` module), `%lt: i1 = fcmp nnan
olt %a, %b`. Validation rejects the reserved words among them, and has no
other rule for any of these ops beyond its signature (`Op.Valid` in
`lean/Koan/Core/Validation.lean`).
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.fast_math import Flags, effects_of
from monk_ir.dialects.core.types import float_format, int_width
from monk_ir.effects import Effects
from monk_ir.ir.attr import WORD, Attr, Type
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def predicates() -> List[String]:
    """The predicates of `icmp`, in the spec's order (`Pred.all`)."""
    return ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"]


def float_predicates() -> List[String]:
    """The predicates of `fcmp`, in the spec's order (`FPred.all`)."""
    return [
        "oeq",
        "one",
        "olt",
        "ole",
        "ogt",
        "oge",
        "ord",
        "ueq",
        "une",
        "ult",
        "ule",
        "ugt",
        "uge",
        "uno",
    ]


def decode_predicate(attrs: List[Attr]) raises:
    """Checks that the attributes of `icmp` are one predicate, or raises why
    they are not."""
    decode_predicate_of("icmp", predicates(), attrs)


def decode_predicate_of(
    op: String, predicates: List[String], attrs: List[Attr]
) raises:
    """Checks that the attributes of the comparison `op` are one of
    `predicates`, or raises why they are not."""
    if len(attrs) == 0:
        raise Error(
            String(op, " has one attribute, its predicate, and has none")
        )
    if len(attrs) != 1:
        raise Error(
            String(op, " has one attribute, its predicate, not ", len(attrs))
        )
    ref p = attrs[0]
    if p.kind() == WORD and p.text() in predicates:
        return
    if p.kind() == WORD:
        raise Error(
            String(
                op,
                "'s predicate is one of ",
                String(", ").join(predicates),
                ", not ",
                p.text(),
            )
        )
    raise Error(String(op, "'s attribute is its predicate, not ", p))


def has_width(t: Type, w: UInt32) -> Bool:
    """Whether `t` is `iN` with `N = w`."""
    var n = int_width(t)
    return Bool(n) and n.value() == w


def decode_icmp(name: String, op: OpTypes) raises -> OpShape:
    """`%lt: i1 = icmp slt %a, %b`, with any of `predicates`."""
    decode_predicate(op.attrs)
    if len(op.operands) == 2 and len(op.results) == 1:
        var w = int_width(op.operands[0])
        if (
            has_width(op.results[0], 1)
            and w
            and has_width(op.operands[1], w.value())
        ):
            return OpShape()
    raise Error(
        String(
            "icmp takes two operands of one integer type and defines one i1,",
            " not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def pure(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def decode_fcmp(name: String, op: OpTypes) raises -> OpShape:
    """`%lt: i1 = fcmp olt %a, %b`, with any of `float_predicates`."""
    var flags = Flags.decode("fcmp", op.attrs)
    try:
        decode_predicate_of("fcmp", float_predicates(), flags.rest)
    except e:
        raise Error(flags.after(String(e)))
    if len(op.operands) == 2 and len(op.results) == 1:
        var f = float_format(op.operands[0])
        var g = float_format(op.operands[1])
        if (
            has_width(op.results[0], 1)
            and f
            and g
            and f.value()[0] == g.value()[0]
            and f.value()[1] == g.value()[1]
        ):
            return OpShape()
    raise Error(
        String(
            (
                "fcmp takes two operands of one float type and defines one i1,"
                " not "
            ),
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def check_fcmp(name: String, cx: OpContext, op: OpTypes) raises:
    """No reserved word among the flags (`Op.Valid`)."""
    var flags: Flags
    try:
        flags = Flags.decode("fcmp", op.attrs)
    except:
        return
    flags.check("fcmp")


def effects_fcmp(name: String, op: OpTypes) -> Effects:
    """It is never UB, and gives poison only for a poison operand, or with
    `nnan` or `ninf` (`Core.Op.effects`)."""
    return effects_of(op.attrs)


def decode_select(name: String, op: OpTypes) raises -> OpShape:
    """`%r: iN = select %c, %a, %b`."""
    if len(op.attrs) > 0:
        raise Error("select takes no attributes")
    if len(op.operands) == 3 and len(op.results) == 1:
        var w = int_width(op.operands[1])
        if (
            has_width(op.operands[0], 1)
            and w
            and has_width(op.operands[2], w.value())
            and has_width(op.results[0], w.value())
        ):
            return OpShape()
    raise Error(
        String(
            "select takes an i1 condition and two operands of one integer",
            " type, and defines one value of that type, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def effects_select(name: String, op: OpTypes) -> Effects:
    """Pure: it gives poison only for a poison condition or a poison operand
    that it chooses (`Core.Op.effects`)."""
    return Effects.pure()


def icmp() -> OpSpec:
    """`icmp`: pure."""
    return OpSpec("icmp", decode_icmp, pure)


def fcmp() -> OpSpec:
    """`fcmp`, whose rule rejects the reserved fast-math words."""
    return OpSpec("fcmp", decode_fcmp, effects_fcmp).with_check(check_fcmp)


def select() -> OpSpec:
    """`select`: pure."""
    return OpSpec("select", decode_select, effects_select)
