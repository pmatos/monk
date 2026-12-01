"""The address of a global: `globaladdr` (`decodeGlobalAddr` in
`lean/Koan/Core/GlobalAddrText.lean`, `globalAddrValue` in
`lean/Koan/Core/GlobalAddr.lean`, `Op.Valid` in
`lean/Koan/Core/Validation.lean`; #237): the port of funk's
`dialects/core/global_addr.rs`.

`globaladdr` has one attribute, the symbol of a global, and no operands, as
in `%p: ptr = globaladdr @msg`, and defines a pointer to the first unit of
that global's allocation. Validation requires that the symbol name a global
of the op's own table, as `call` names its callee, and that the result be a
pointer of the global's memory. It is pure: it is never UB, and its result
is never poison.
"""

from monk_ir.dialects.core import symbol_addr
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes
from monk_ir.text.chars import print_symbol


def decode(op: OpTypes) raises -> Tuple[String, UInt32]:
    """The global's symbol and the memory of the pointer that `globaladdr`
    defines."""
    return symbol_addr.decode(
        "globaladdr", "a global's symbol, such as @msg", op
    )


def decode_op(name: String, op: OpTypes) raises -> OpShape:
    """`%p: ptr = globaladdr @msg`."""
    _ = decode(op)
    return OpShape()


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """The symbol names a global of the op's own table, of the result's
    memory."""
    var sn = decode(op)
    var n = sn[1]
    var sym = print_symbol(sn[0])
    var g = cx.symbols.global_(sn[0])
    if not g:
        raise Error(String("globaladdr ", sym, " names no global of its table"))
    if g.value().memory != UInt64(n):
        raise Error(
            String(
                "globaladdr ",
                sym,
                " is a global of memory ",
                g.value().memory,
                ", but its result is a pointer of memory ",
                n,
            )
        )


def effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def globaladdr() -> OpSpec:
    """`globaladdr`: pure."""
    return OpSpec("globaladdr", decode_op, effects).with_check(check)
