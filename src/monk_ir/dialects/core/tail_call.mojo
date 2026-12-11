"""Proper tail calls: `tail_call` and `tail_call_indirect`
(`lean/Koan/Core/Ops.lean`, `Op.decode` in `lean/Koan/Core/Text.lean`,
`Op.Valid` in `lean/Koan/Core/Validation.lean`, ADR-2026-11-09-1553).

Each ends its block, binds nothing and has no successors: its callee runs
in its caller's place and returns to its caller's caller. `tail_call` has
one attribute, its callee's symbol, as in `tail_call @sum %m, %a @0`.
Its callee must be a function of the module, never an external declaration
(the human's ruling of 2026-12-05 on #54, Q3 A); its operand types are
the callee's parameter types, and the callee's result types are the
caller's. Its effects are control alone, and a caller sees its callee's
summary as for `call`.

`tail_call_indirect` calls through the pointer of memory zero that is its
first operand, as in `tail_call_indirect params(i32) %p, %x @0`. Its one
attribute spells the types of its other operands. It has no rule beyond
its text: the function that the pointer picks when it runs must take
those types, return the caller's, and mark each result that the caller
marks `sext` or `zext` the same way, or the tail call is UB (the human's
ruling of 2026-12-09 on #248). Its effects are may-UB and control.
"""

from monk_ir.dialects.core.call import call_target, callee, foreign
from monk_ir.dialects.core.call import matches_types
from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.control import control, control_ub, terminator
from monk_ir.ir.attr import Type
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes
from monk_ir.text.chars import print_symbol


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`tail_call @f %a, %b`."""
    var f = callee(op)
    if len(op.results) > 0:
        raise Error("tail_call defines no values")
    if case .Some(t) = foreign(op.operands):
        raise Error(String("tail_call passes values of core types, not ", t))
    var shape = terminator(0)
    shape.add_callee_ref(f^)
    return shape^


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """The callee is a definition of this table that takes the operand
    types and returns the caller's result types."""
    var f = callee(op)
    var sym = print_symbol(f)
    var passes = type_list(op.operands)
    if case .Some(t) = cx.symbols.func_type(f):
        if t.params == op.operands and t.results == cx.results:
            return
        raise Error(
            String(
                "tail_call ",
                sym,
                " passes ",
                passes,
                " from a function that returns ",
                type_list(cx.results),
                ", but ",
                sym,
                " takes ",
                type_list(t.params),
                " and returns ",
                type_list(t.results),
            )
        )
    if f in cx.symbols.externs:
        raise Error(
            String(
                "tail_call ",
                sym,
                " names an external declaration: a tail call's callee is",
                " a function of the module",
            )
        )
    raise Error(
        String(
            "tail_call ",
            sym,
            " passes ",
            passes,
            ", but no function is named ",
            sym,
        )
    )


def tail_call() -> OpSpec:
    """`tail_call`: it ends its block and runs its callee in its caller's
    place."""
    return (
        OpSpec("tail_call", decode, control)
        .with_check(check)
        .with_callee(call_target)
    )


def decode_indirect(name: String, op: OpTypes) raises -> OpShape:
    """`tail_call_indirect params(i32) %p, %x`: the first operand supplies
    the callee and the attribute spells the types of the others."""
    if len(op.operands) == 0 or op.operands[0] != Type.word("ptr"):
        raise Error(
            "tail_call_indirect requires a callee pointer of memory zero"
        )
    if len(op.results) > 0:
        raise Error("tail_call_indirect defines no values")
    if len(op.attrs) != 1 or not matches_types(
        op.attrs[0], "params", op.operands, 1
    ):
        raise Error("tail_call_indirect params must match its operands")
    var shape = terminator(0)
    shape.picks_callee = True
    return shape^


def indirect() -> OpSpec:
    """`tail_call_indirect`: a missing or incompatible function gives
    immediate UB in the pick rule."""
    return OpSpec("tail_call_indirect", decode_indirect, control_ub)
