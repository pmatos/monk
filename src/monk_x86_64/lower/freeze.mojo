"""Poison control: `freeze` (`dialects/core/freeze.mojo` in `monk_ir`).

Native code holds no poison: every value is the bits in its slot, and an
op whose result would be poison writes some bits there all the same. So
`freeze` copies its operand's bits into its own slot, which no other op
writes. Every use of the result loads that one slot, so every use sees
the same bits (ADR-2026-10-29-2006, ADR-2026-10-30-2248). An `i128` is
copied whole, both halves into the result's two slots, so the halves of
a frozen value stay one value: every use reads the same 128 bits
(`docs/decisions/x86-64-backend-lowering.md#lowering-i128`).
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, is_pair


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is `freeze`."""
    if name == "freeze":
        return freeze
    return None


def freeze(mut cx: Cx, op: Op) raises Unlowered:
    """`%f: iN = freeze %x`."""
    if len(op.operands) != 1 or len(op.results) != 1:
        raise Unlowered.why("freeze takes one operand and defines one value")
    ref x = op.operands[0]
    ref f = op.results[0]
    if is_pair(cx, op):
        cx.load_pair(Reg.Rax, Reg.Rdx, x)
        cx.store_pair(f.name, Reg.Rax, Reg.Rdx)
        return
    _ = cx.width(f.name)
    cx.load(Reg.Rax, x)
    cx.store(f.name, Reg.Rax)
