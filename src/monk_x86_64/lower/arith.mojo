"""Integer arithmetic: `add`, `sub` and `mul` with their flags
(`dialects/core/arith.mojo` in `monk_ir`).

Each op wraps modulo `2^N`. The low `N` bits of a 64-bit sum, difference
or product depend only on the low `N` bits of the operands, so one 64-bit
`addq`, `subq` or `imulq` computes the op at every width up to 64,
whatever the bits above `N` hold
(`docs/decisions/x86-64-backend.md#values-and-widths`).

At `i128` the halves are in `%rax` and `%rdx`
(`docs/decisions/x86-64-backend-lowering.md#lowering-i128`). `add` is
`addq` of the low halves and `adcq` of the high ones, which adds the
carry, and `sub` is `subq` and `sbbq`, which subtracts the borrow. `mul`
keeps the low 128 bits of the product: `mulq` gives the whole 128-bit
product of the low halves, and the two cross products, each the low 64
bits of one low half times the other high half, add into its high half.
The product of the high halves is a multiple of `2^128`.

A broken `nuw` or `nsw` gives poison, which any value of the type
refines (ADR-2026-10-29-2008), so a flagged op is lowered as the op
without flags: its result is then the wrapped one (ADR-2026-10-30-2248).
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, is_pair


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is integer arithmetic."""
    if name == "add":
        return add
    if name == "sub":
        return sub
    if name == "mul":
        return mul
    return None


def add(mut cx: Cx, op: Op) raises Unlowered:
    """`%s: iN = add %a, %b`."""
    if is_pair(cx, op):
        return halves(cx, op, "addq", "adcq")
    return binary(cx, op, "addq")


def sub(mut cx: Cx, op: Op) raises Unlowered:
    """`%d: iN = sub %a, %b`: `%a` minus `%b`."""
    if is_pair(cx, op):
        return halves(cx, op, "subq", "sbbq")
    return binary(cx, op, "subq")


def mul(mut cx: Cx, op: Op) raises Unlowered:
    """`%p: iN = mul %a, %b`. The low 64 bits of a product are the same
    read as signed or as unsigned, so the signed `imulq` serves both."""
    if not is_pair(cx, op):
        return binary(cx, op, "imulq")
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why("mul takes two operands and defines one value")
    var sa = cx.slot(op.operands[0])
    var sb = cx.slot(op.operands[1])
    var rax = Reg.Rax.q()
    var rcx = Reg.Rcx.q()
    cx.asm.ins("movq", String(sa, ", ", rax))
    cx.asm.ins("mulq", String(sb))
    cx.asm.ins("movq", String(sa, ", ", rcx))
    cx.asm.ins("imulq", String(sb.high(), ", ", rcx))
    cx.asm.ins("addq", String(rcx, ", %rdx"))
    cx.asm.ins("movq", String(sa.high(), ", ", rcx))
    cx.asm.ins("imulq", String(sb, ", ", rcx))
    cx.asm.ins("addq", String(rcx, ", %rdx"))
    cx.store_pair(op.results[0].name, Reg.Rax, Reg.Rdx)


def binary(mut cx: Cx, op: Op, mnemonic: StringSpan) raises Unlowered:
    """Loads `%a` into `%rax`, applies `mnemonic` with `%b`'s slot as
    its source, and stores `%rax` as the result."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes two operands and defines one value")
        )
    ref r = op.results[0]
    _ = cx.width(r.name)
    cx.load(Reg.Rax, op.operands[0])
    var b = cx.slot(op.operands[1])
    cx.asm.ins(mnemonic, String(b, ", ", Reg.Rax.q()))
    cx.store(r.name, Reg.Rax)


def halves(
    mut cx: Cx, op: Op, low: StringSpan, high: StringSpan
) raises Unlowered:
    """`binary` at `i128`: loads `%a` into `%rax` and `%rdx`, applies
    `low` to the low halves and then `high` to the high ones, with `%b`'s
    slots as their sources, and stores the pair as the result. `high`
    comes right after `low`, so that `adcq` and `sbbq` read the carry or
    borrow that `addq` and `subq` leave."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes two operands and defines one value")
        )
    cx.load_pair(Reg.Rax, Reg.Rdx, op.operands[0])
    var b = cx.slot(op.operands[1])
    cx.asm.ins(low, String(b, ", ", Reg.Rax.q()))
    cx.asm.ins(high, String(b.high(), ", ", Reg.Rdx.q()))
    cx.store_pair(op.results[0].name, Reg.Rax, Reg.Rdx)
