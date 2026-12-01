"""Conversions between float formats: `fpext` from `f32` to `f64` and
`fptrunc` from `f64` to `f32` (`dialects/core/float_convert.mojo` in
`monk_ir`;
`docs/decisions/x86-64-backend-lowering-floats.md#conversions-between-formats`).

Each is one SSE2 instruction on the operand's slot: `cvtss2sd`, which is
exact, and `cvtsd2ss`, which rounds as MXCSR says, and its default mode
is round to nearest even, as `round(rne)` asks. Each keeps the sign of a
zero and an infinity, honours subnormals, since nothing sets MXCSR's
flush-to-zero or denormals-are-zero bits, gives an infinity of its sign
on overflow and a zero of its sign on underflow. A NaN gives a quiet NaN,
which koan lets be any NaN (ADR-2026-11-09-1549).

The result goes to its slot with `movq`, so the bits of an `f32` slot
above its 32 are unspecified. Every other pair of formats has an `f16`,
`bf16` or `f128` side, whose width the backend reports where it is
defined, as for every other float op. M1 has no floating-point
exceptions, so no op looks at MXCSR's flags.
"""

from monk_ir.ir.body import Op

from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.lower.farith import format


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it converts between float
    formats."""
    if name == "fpext" or name == "fptrunc":
        return convert
    return None


def convert(mut cx: Cx, op: Op) raises Unlowered:
    """`%d: f64 = fpext %f` and `%f: f32 = fptrunc round(rne) %d`: one
    conversion of `%x`'s slot into `%xmm0`."""
    if len(op.operands) != 1 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes one operand and defines one value")
        )
    ref x = op.operands[0]
    ref r = op.results[0]
    var from_ = format(cx, op, x).suffix
    var to = format(cx, op, r.name).suffix
    var ins: String
    if from_ == "ss" and to == "sd":
        ins = "cvtss2sd"
    elif from_ == "sd" and to == "ss":
        ins = "cvtsd2ss"
    else:
        raise Unlowered.why(String(op.name, " converts between f32 and f64"))
    var sx = cx.slot(x)
    var sr = cx.slot(r.name)
    cx.asm.ins(ins, String(sx, ", %xmm0"))
    cx.asm.ins("movq", String("%xmm0, ", sr))
