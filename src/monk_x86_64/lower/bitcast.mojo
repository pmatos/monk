"""Bit casts: `bitcast` between `f32` and `i32`, and between `f64` and
`i64` (`dialects/core/bitcast.mojo` in `monk_ir`;
`docs/decisions/x86-64-backend-lowering-floats.md#bit-casts`).

A float is its bits in one slot, as an integer is, and the bits of either
above its width are unspecified
(`docs/decisions/x86-64-backend.md#values-and-widths`). So a bit cast is
a copy of the slot through `%rax`, in either direction: no SSE
instruction runs, so a NaN's sign and payload come through as they are,
a signalling NaN's included. An `f16`, `bf16` or `f128` operand or
result has a width that the backend reports where it is defined, as for
every other float op.
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is `bitcast`."""
    if name == "bitcast":
        return copy
    return None


def copy(mut cx: Cx, op: Op) raises Unlowered:
    """`%b: i32 = bitcast %f` and `%f: f32 = bitcast %b`: `%x`'s slot, copied
    to the result's. `ptr_expose` and `ptr_from_int` lower so too
    (`ptr_int.mojo`)."""
    if len(op.operands) != 1 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes one operand and defines one value")
        )
    ref x = op.operands[0]
    ref r = op.results[0]
    _ = cx.width(r.name)
    _ = cx.width(x)
    cx.load(Reg.Rax, x)
    cx.store(r.name, Reg.Rax)
