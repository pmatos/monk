"""The core dialect: the small, CPU-shaped dialect of M0
(`lean/Koan/Core/`). The port of funk's `dialects/core/mod.rs`.

Its types are the integers `iN`, the floats `float<e,m>` and the pointers
`ptr<N>`. Each op family lives in a file of its own and registers its ops in
`dialect`: the tracer registers `const`, `add` and `ret`, the arithmetic
family (pmatos/funk#14) `sub`, `mul`, the flags of all three and `freeze`, the
bitwise family (pmatos/funk#15) `and`, `or`, `xor`, `shl`, `lshr` and `ashr`, the
width changes (pmatos/funk#17) `zext`, `sext` and `trunc`, the division family (pmatos/funk#18)
`sdiv`, `udiv`, `srem`, `urem` and the flag `exact`, the comparison
family (pmatos/funk#16) `icmp` with its predicates and `select`, the branches (pmatos/funk#19)
`br` and `cond_br`, and the calls (pmatos/funk#20) `call`. pmatos/funk#122 adds the constant
`poison` beside `const`, and pmatos/funk#228 the terminator `unreachable` beside
`ret`. pmatos/funk#229 adds float constants to `const`, the float comparison `fcmp`,
and the float arithmetic `fadd`, `fsub`, `fmul`, `fdiv`, `fneg`, `fabs`,
`sqrt` and `fma`, pmatos/funk#310 the remainders `frem` and `fmod`, and pmatos/funk#242 their
fast-math flags. pmatos/funk#241 adds the bit cast `bitcast` between a float and an
integer of its width, the conversions from integers to floats `sitofp` and
`uitofp`, the conversions between float formats `fpext` and `fptrunc`, and
the conversions from floats to integers `fptosi` and `fptoui`. pmatos/funk#231 adds
the pointer offset `ptradd`, the stack allocation `alloca`, the load
`load` and the store `store`, and pmatos/funk#264 loads, stores and allocations of
floats. pmatos/funk#236 adds the field address `fieldaddr`, #49 the address of a
global `globaladdr`, and #48 the address of a function `funcaddr`. pmatos/funk#234
adds the copy `memcpy`, the move `memmove` and the fill `memset`, and pmatos/funk#232
`ptr_expose` and `ptr_from_int`, which turn pointers into integers and
back. #54 adds the proper tail calls `tail_call` and `tail_call_indirect`.
A later family adds a file and a line here.
"""


from monk_ir.dialects.core import (
    alloca,
    arith,
    bitcast,
    bitwise,
    call,
    compare,
    constant,
    control,
    div,
    field_addr,
    float_arith,
    float_convert,
    float_to_int,
    freeze,
    func_addr,
    global_addr,
    inline_asm,
    int_to_float,
    load,
    memcopy,
    memset,
    pointer,
    ptr_int,
    store,
    tail_call,
    tail_call_rule,
    width,
)
from monk_ir.dialects.core.types import core_types
from monk_ir.registry.registry import CORE, Dialect, Registry
from monk_ir.registry.spec import FuncSpec
from monk_sys.panic import panic

comptime NAME = CORE
"""The core dialect's name."""


def dialect() -> Dialect:
    """The core dialect, ready to register."""
    var core = (
        Dialect(NAME)
        .with_types(core_types())
        .op(constant.const())
        .op(arith.wrap("add"))
        .op(arith.wrap("sub"))
        .op(arith.wrap("mul"))
        .op(freeze.freeze())
        .op(constant.poison())
        .op(bitwise.bitwise("and"))
        .op(bitwise.bitwise("or"))
        .op(bitwise.bitwise("xor"))
        .op(bitwise.bitwise("shl"))
        .op(bitwise.bitwise("lshr"))
        .op(bitwise.bitwise("ashr"))
        .op(width.cast("zext"))
        .op(width.cast("sext"))
        .op(width.cast("trunc"))
        .op(div.sdiv())
        .op(div.udiv())
        .op(div.srem())
        .op(div.urem())
        .op(compare.icmp())
        .op(compare.fcmp())
        .op(compare.select())
        .op(control.br())
        .op(control.cond_br())
        .op(control.ret())
        .op(control.unreachable())
        .op(call.call())
        .op(inline_asm.asm_op())
        .op(call.indirect())
        .op(tail_call.tail_call())
        .op(tail_call.indirect())
        .func_rule(FuncSpec(tail_call_rule.check))
        .op(bitcast.bitcast())
        .op(int_to_float.sitofp())
        .op(int_to_float.uitofp())
        .op(float_convert.fpext())
        .op(float_convert.fptrunc())
        .op(pointer.ptradd())
        .op(field_addr.fieldaddr())
        .op(global_addr.globaladdr())
        .op(func_addr.funcaddr())
        .op(alloca.alloca())
        .op(load.load())
        .op(store.store())
        .op(memcopy.memcpy())
        .op(memcopy.memmove())
        .op(memset.memset())
        .op(ptr_int.ptr_expose())
        .op(ptr_int.ptr_from_int())
        .op(float_to_int.fptosi())
        .op(float_to_int.fptoui())
    )
    for spec in float_arith.float_arith_ops():
        core = core^.op(spec.copy())
    return core^


def core_registry() -> Registry:
    """A registry with the core dialect (funk's `Registry::core`)."""
    var r = Registry()
    try:
        r.register(dialect())
    except e:
        panic(String("the core dialect registers: ", e))
    return r^
