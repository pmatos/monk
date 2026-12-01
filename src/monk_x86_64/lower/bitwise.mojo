"""Bitwise ops and shifts: `and`, `or`, `xor`, `shl`, `lshr` and `ashr`
(`dialects/core/bitwise.mojo` in `monk_ir`).

Bit `i` of `and`, `or` and `xor` depends only on bit `i` of each operand,
so one 64-bit `andq`, `orq` or `xorq` computes the op at every width,
whatever the bits above `N` hold
(`docs/decisions/x86-64-backend.md#values-and-widths`).

A shift is one 64-bit `shlq`, `shrq` or `sarq` by `%cl`. Its amount is
read as unsigned, so it is first zero-extended from `N` bits. The low `N`
bits of `shl` depend only on the low `N` bits of its value, but a right
shift brings the bits above `N` down, so `lshr` zero-extends its value
and `ashr` sign-extends it
(`docs/decisions/x86-64-backend.md#values-and-widths`). x86 masks the
count of a 64-bit shift to its low 6 bits. An amount below `N` is below
64, so the mask keeps it: every shift by less than `N` is exact, at every
width, `i1` included, where the only such amount is `0`. No code tests
the amount: a shift by `N` or more gives poison, which any value of the
type refines (ADR-2026-10-29-2008), so it gives whatever the masked shift
gives (ADR-2026-10-30-2248).

At `i128` (`docs/decisions/x86-64-backend-lowering.md#lowering-i128`),
`and`, `or` and `xor` apply to each half. A shift reads its amount's low
half only: an amount below 128 is that half, and any other gives poison.
The value's halves are shifted together by `%cl` with `shldq` or `shrdq`,
which move bits from one half into the other, and the half they fill is
shifted with `shlq`, `shrq` or `sarq`. x86 masks those counts to 6 bits,
so that is the shift by the amount modulo 64. When bit 6 of `%cl` is set,
the amount is 64 or more and the halves must move one place further: two
`cmovneq` put the shifted half into the other, and fill it with zeros or,
for `ashr`, the sign. No code branches on the amount, and an amount of
128 or more gives whatever that sequence gives for its low 7 bits.
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.arith import binary, halves
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, is_pair
from monk_x86_64.width import Ext, extend


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a bitwise op or a shift."""
    if name == "and":
        return and_
    if name == "or":
        return or_
    if name == "xor":
        return xor
    if name == "shl":
        return shl
    if name == "lshr":
        return lshr
    if name == "ashr":
        return ashr
    return None


def and_(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: iN = and %a, %b`."""
    each_bit(cx, op, "andq")


def or_(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: iN = or %a, %b`."""
    each_bit(cx, op, "orq")


def xor(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: iN = xor %a, %b`."""
    each_bit(cx, op, "xorq")


def each_bit(mut cx: Cx, op: Op, mnemonic: StringSpan) raises Unlowered:
    """`mnemonic` on the operands, or at `i128` on each of their halves."""
    if is_pair(cx, op):
        return halves(cx, op, mnemonic, mnemonic)
    binary(cx, op, mnemonic)


def shl(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: iN = shl %a, %n`: `%a` shifted left by `%n`, filling with zeros."""
    shift(cx, op, None, "shlq")


def lshr(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: iN = lshr %a, %n`: `%a` shifted right by `%n`, filling with
    zeros."""
    shift(cx, op, Ext.Zero, "shrq")


def ashr(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: iN = ashr %a, %n`: `%a` shifted right by `%n`, filling with
    copies of its sign bit."""
    shift(cx, op, Ext.Sign, "sarq")


def shift(
    mut cx: Cx, op: Op, ext: Optional[Ext], mnemonic: StringSpan
) raises Unlowered:
    """Loads `%a` into `%rax` and extends it by `ext`, if any, loads `%n`
    into `%rcx` and zero-extends it, applies `mnemonic` by `%cl`, and
    stores `%rax` as the result."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes two operands and defines one value")
        )
    if is_pair(cx, op):
        return shift_pair(cx, op, ext)
    ref r = op.results[0]
    var w = cx.width(r.name)
    cx.load(Reg.Rax, op.operands[0])
    if ext:
        extend(cx.asm, ext.value(), w, Reg.Rax)
    cx.load(Reg.Rcx, op.operands[1])
    extend(cx.asm, Ext.Zero, w, Reg.Rcx)
    cx.asm.ins(mnemonic, String(Reg.Rcx.at(8), ", ", Reg.Rax.q()))
    cx.store(r.name, Reg.Rax)


def shift_pair(mut cx: Cx, op: Op, ext: Optional[Ext]) raises Unlowered:
    """`shift` at `i128`: `%a` in `%rdx:%rax`, shifted by the low half of
    `%n` in `%rcx`. `shl` moves bits up, from `%rax` into `%rdx`; `lshr`
    (`ext` zero) and `ashr` (`ext` sign) move them down, from `%rdx` into
    `%rax`, filling with zeros or with the sign, which `%rsi` holds."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes two operands and defines one value")
        )
    var rax = Reg.Rax.q()
    var rdx = Reg.Rdx.q()
    var rsi = Reg.Rsi.q()
    var cl = Reg.Rcx.at(8)
    cx.load_pair(Reg.Rax, Reg.Rdx, op.operands[0])
    cx.load(Reg.Rcx, op.operands[1])
    # `from_` is the half that moves into `into` when the amount is 64 or
    # more; `into` then takes `from_` and `from_` takes the fill in `%rsi`.
    var from_: String
    var into: String
    if not ext:
        cx.asm.ins("shldq", String(cl, ", ", rax, ", ", rdx))
        cx.asm.ins("shlq", String(cl, ", ", rax))
        cx.asm.ins("xorl", "%esi, %esi")
        from_ = rax
        into = rdx
    else:
        cx.asm.ins("shrdq", String(cl, ", ", rdx, ", ", rax))
        if ext.value() == Ext.Sign:
            cx.asm.ins("movq", String(rdx, ", ", rsi))
            cx.asm.ins("sarq", String("$63, ", rsi))
            cx.asm.ins("sarq", String(cl, ", ", rdx))
        else:
            cx.asm.ins("shrq", String(cl, ", ", rdx))
            cx.asm.ins("xorl", "%esi, %esi")
        from_ = rdx
        into = rax
    cx.asm.ins("testb", String("$64, ", cl))
    cx.asm.ins("cmovneq", String(from_, ", ", into))
    cx.asm.ins("cmovneq", String(rsi, ", ", from_))
    cx.store_pair(op.results[0].name, Reg.Rax, Reg.Rdx)
