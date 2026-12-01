"""Division and remainder: `sdiv`, `udiv`, `srem` and `urem`
(`dialects/core/div.mojo` in `monk_ir`;
`docs/decisions/x86-64-backend-lowering.md#division`).

Each op is one `idiv` (`sdiv`, `srem`) or `div` (`udiv`, `urem`) of the
op's own size: `b`, `w`, `l` or `q` for `i8`, `i16`, `i32` and `i64`.
The divisor is `%rcx` at that size, which reads only the value's bits.
The dividend is `%rax` at that size, widened into the high half that the
instruction also reads: by sign with `cbtw`, `cwtd`, `cltd` or `cqto`,
by zero with `movzbl %al, %eax`, which clears `%ah`, or with
`xorl %edx, %edx`. The quotient is in `%al`, `%ax`, `%eax` or `%rax`;
the remainder in `%ah`, `%dx`, `%edx` or `%rdx`. `i1` has no division of
its own: both operands are extended to 64 bits
(`docs/decisions/x86-64-backend.md#values-and-widths`) and divided as
`i8`.

No code tests the divisor. A zero divisor, and the signed minimum
divided by `-1`, are immediate UB in the source, so whatever `idiv` or
`div` does on them, a trap included, is correct. A broken `exact` gives
poison, which any value refines (ADR-2026-10-29-2008), so `exact`
lowers as the plain quotient (ADR-2026-10-30-2248).

No instruction divides 128 bits by 128 bits, so each op at `i128` is a
call of a routine of the runtime helper `div128.s`, which the module's
own object file carries
(`docs/decisions/x86-64-backend-lowering.md#division-at-i128`). The call
passes the operands and takes the result as System V passes and returns
an `__int128`, and the routine clobbers only registers that System V
lets a callee clobber, none of which holds a value from one op to the
next (`docs/decisions/x86-64-backend-lowering.md#division-at-i128`).
"""

from monk_ir.dialects.core.types import int_width
from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.lower.div128_s import DIV128_S
from monk_x86_64.width import PAIR, Ext, extend

comptime HELPER = DIV128_S
"""The runtime helper: the routines that divide at `i128`, as assembly,
which `module` appends once to a module that calls one."""

comptime HELPER_STACK: UInt64 = 24
"""The bytes of stack that a call of a routine of `HELPER` uses below
the caller's `%rsp`: its return address, the sign that
`__funk_rt_sdiv128` and `__funk_rt_srem128` push, and their call of
`__funk_rt_udivmod128` or `__funk_rt_magnitudes`."""


def helper(op: Op) -> Optional[String]:
    """The routine of `HELPER` that `op` calls, if it is a division at
    `i128`."""
    var routine: String
    if op.name == "sdiv":
        routine = "__funk_rt_sdiv128"
    elif op.name == "udiv":
        routine = "__funk_rt_udiv128"
    elif op.name == "srem":
        routine = "__funk_rt_srem128"
    elif op.name == "urem":
        routine = "__funk_rt_urem128"
    else:
        return None
    if len(op.results) != 1:
        return None
    var w = int_width(op.results[0].ty)
    if w and w.value() == PAIR:
        return routine^
    return None


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a division or remainder."""
    if name == "sdiv":
        return sdiv
    if name == "udiv":
        return udiv
    if name == "srem":
        return srem
    if name == "urem":
        return urem
    return None


def sdiv(mut cx: Cx, op: Op) raises Unlowered:
    """`%q: iN = sdiv %a, %b`: the quotient rounded towards zero."""
    divide(cx, op, Ext.Sign, False)


def udiv(mut cx: Cx, op: Op) raises Unlowered:
    """`%q: iN = udiv %a, %b`."""
    divide(cx, op, Ext.Zero, False)


def srem(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: iN = srem %a, %b`: the remainder of `sdiv`, with the sign of
    `%a`."""
    divide(cx, op, Ext.Sign, True)


def urem(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: iN = urem %a, %b`."""
    divide(cx, op, Ext.Zero, True)


def divide(mut cx: Cx, op: Op, ext: Ext, remainder: Bool) raises Unlowered:
    """Loads `%a` into `%rax` and `%b` into `%rcx`, divides them, reading
    both as `ext` says, and stores the quotient, or the remainder when
    `remainder` is set, as the result. At `i128` it loads `%a` into
    `%rsi:%rdi` and `%b` into `%rcx:%rdx`, calls the op's routine of
    `HELPER`, and stores `%rdx:%rax`."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes two operands and defines one value")
        )
    ref a = op.operands[0]
    ref b = op.operands[1]
    ref r = op.results[0]
    var w = cx.width(r.name)
    var routine = helper(op)
    if routine:
        cx.load_pair(Reg.Rdi, Reg.Rsi, a)
        cx.load_pair(Reg.Rdx, Reg.Rcx, b)
        cx.asm.ins("call", routine.value())
        cx.store_pair(r.name, Reg.Rax, Reg.Rdx)
        return
    cx.load(Reg.Rax, a)
    cx.load(Reg.Rcx, b)
    if w == 1:
        extend(cx.asm, ext, 1, Reg.Rax)
        extend(cx.asm, ext, 1, Reg.Rcx)
    var size = max(w, UInt32(8))
    var suffix: String
    if size == 8:
        suffix = "b"
    elif size == 16:
        suffix = "w"
    elif size == 32:
        suffix = "l"
    else:
        suffix = "q"
    var rax = Reg.Rax
    var rdx = Reg.Rdx
    if ext == Ext.Sign:
        if size == 8:
            cx.asm.ins0("cbtw")
        elif size == 16:
            cx.asm.ins0("cwtd")
        elif size == 32:
            cx.asm.ins0("cltd")
        else:
            cx.asm.ins0("cqto")
    elif size == 8:
        cx.asm.ins("movzbl", String(rax.at(8), ", ", rax.at(32)))
    else:
        cx.asm.ins("xorl", String(rdx.at(32), ", ", rdx.at(32)))
    var mnemonic = String("idiv" if ext == Ext.Sign else "div", suffix)
    cx.asm.ins(mnemonic, Reg.Rcx.at(size))
    var out = rax
    if remainder:
        if size == 8:
            cx.asm.ins("movb", String("%ah, ", rax.at(8)))
        else:
            out = rdx
    cx.store(r.name, out)
