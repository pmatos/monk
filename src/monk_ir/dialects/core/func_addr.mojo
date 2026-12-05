"""The address of a function: `funcaddr` (`decodeFuncAddr` in
`lean/Koan/Core/FuncAddrText.lean`, `funcAddrValue` in
`lean/Koan/Core/FuncAddr.lean`, `Op.Valid` and `Op.symbolRefs` in
`lean/Koan/Core/Validation.lean`; #48): the port of funk's
`dialects/core/func_addr.rs`.

`funcaddr` has one attribute, the symbol of a function, and no operands, as
in `%p: ptr = funcaddr @f`, and defines a pointer to that function's
allocation, which has no units (the human's ruling of 2026-11-19 on #48,
Q1). Validation requires that the symbol name a function of the op's own
table, as `call` names its callee, and that the result be a pointer of
memory 0. It is pure: it is never UB, and its result is never poison.
"""

from monk_ir.dialects.core import symbol_addr
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes
from monk_ir.text.chars import print_symbol


def decode(op: OpTypes) raises -> Tuple[String, UInt32]:
    """The function's symbol and the memory of the pointer that `funcaddr`
    defines."""
    return symbol_addr.decode("funcaddr", "a function's symbol, such as @f", op)


def decode_op(name: String, op: OpTypes) raises -> OpShape:
    """`%p: ptr = funcaddr @f`. The symbol is one the op refers to as a
    callee, so the verifier checks that it names a definition or an
    external declaration of the op's table (`Op.symbolRefs`)."""
    var s = OpShape()
    s.add_callee_ref(decode(op)[0])
    return s^


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """The result is a pointer of memory 0, where every function's
    allocation is."""
    var sn = decode(op)
    if sn[1] == 0:
        return
    raise Error(
        String(
            "funcaddr ",
            print_symbol(sn[0]),
            " gives a pointer of memory 0, where functions are, but its",
            " result is a pointer of memory ",
            sn[1],
        )
    )


def effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def funcaddr() -> OpSpec:
    """`funcaddr`: pure."""
    return OpSpec("funcaddr", decode_op, effects).with_check(check)
