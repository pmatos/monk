"""Width changes: `zext`, `sext` and `trunc` (`dialects/core/width.mojo`
in `monk_ir`). This file is `cast.mojo` because `width` is the module that
knows how values sit in registers.

A value of `iN` is the low `N` bits of its slot, and the bits above are
unspecified (`docs/decisions/x86-64-backend.md#values-and-widths`). So
`zext` and `sext` read their operand's top bit and the bits above it:
each extends its operand from `M` bits to all 64 with `width.extend`,
by zero or by sign, and the low `N` bits of that are the result. `trunc`
reads no bit above `N`: the low `N` bits of its operand's slot are
already its result, so it is a copy, whatever the bits above hold.

An `i128` result's low half is the operand extended to 64 bits, and its
high half is zero for `zext`, and for `sext` 64 copies of the extended
value's top bit, which `sarq $63` makes. `trunc` from `i128` copies its
operand's low half, whose low `N` bits are the result
(`docs/decisions/x86-64-backend-lowering.md#lowering-i128`).
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.width import PAIR, Ext, extend


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it changes a width."""
    if name == "zext":
        return zext
    if name == "sext":
        return sext
    if name == "trunc":
        return trunc
    return None


def zext(mut cx: Cx, op: Op) raises Unlowered:
    """`%w: iN = zext %x`: `%x` with zeros above its `M` bits."""
    change(cx, op, Ext.Zero)


def sext(mut cx: Cx, op: Op) raises Unlowered:
    """`%w: iN = sext %x`: `%x` with copies of its top bit above its `M`
    bits."""
    change(cx, op, Ext.Sign)


def trunc(mut cx: Cx, op: Op) raises Unlowered:
    """`%w: iN = trunc %x`: the low `N` bits of `%x`."""
    change(cx, op, None)


def change(mut cx: Cx, op: Op, ext: Optional[Ext]) raises Unlowered:
    """Loads `%x` into `%rax`, extends it from its width by `ext` if there
    is one, and stores `%rax` as the result."""
    if len(op.operands) != 1 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes one operand and defines one value")
        )
    ref x = op.operands[0]
    ref r = op.results[0]
    var n = cx.width(r.name)
    var m = cx.width(x)
    cx.load(Reg.Rax, x)
    # A `trunc` from `i128` loads its operand's low half.
    if ext:
        if m == PAIR:
            raise Unlowered.why("an i128 extends to no wider width")
        extend(cx.asm, ext.value(), m, Reg.Rax)
    if n != PAIR:
        return cx.store(r.name, Reg.Rax)
    if not ext:
        raise Unlowered.why("trunc gives no i128")
    if ext.value() == Ext.Zero:
        cx.asm.ins("xorl", "%edx, %edx")
    else:
        var rdx = Reg.Rdx.q()
        cx.asm.ins("movq", String(Reg.Rax.q(), ", ", rdx))
        cx.asm.ins("sarq", String("$63, ", rdx))
    cx.store_pair(r.name, Reg.Rax, Reg.Rdx)
