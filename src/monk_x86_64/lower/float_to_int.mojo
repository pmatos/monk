"""Conversions from floats to integers: `fptosi` and `fptoui`
(`dialects/core/float_to_int.mojo` in `monk_ir`;
`docs/decisions/x86-64-backend-lowering-floats.md#conversions-to-integers`),
from `f32` and `f64` to `i1` up to `i128`.

Both truncate toward zero, and an integer that `iN` does not hold, an
infinity or a NaN gives poison. Native code holds no poison, so any
value refines it (ADR-2026-10-30-2248): the code must give the exact
integer only where the source gives one, and may give anything
elsewhere. So it checks a range only where the instruction's own range
is narrower than `iN`'s.

SSE2's `cvttss2siq` and `cvttsd2siq` truncate toward zero into a signed
64-bit integer, exactly for every float from `-2^63` up to below `2^63`,
and give `-2^63` for any other. That covers `fptosi` to every width up
to `i64`, and `fptoui` to every width below `i64`: each in-range value
is exact, and its low `N` bits are the result, since the bits of a slot
above its width are unspecified
(`docs/decisions/x86-64-backend.md#values-and-widths`).

`fptoui` to `i64` holds values from `2^63` up to below `2^64` too. One at
or above `2^63`, by `ucomiss` or `ucomisd`, has `2^63` subtracted first,
which is exact by Sterbenz's lemma, since the float is from `2^63` up to
below twice that, and gets the top bit back after the conversion.

An `i128` has no instruction. An `f32` operand goes to `f64` first, with
`cvtss2sd`, which is exact. The code reads the `f64`'s bits: its
mantissa with the hidden bit, and its exponent, and shifts the mantissa
into `%rdx:%rax`, right for a number below `2^52` and left above, across
the halves with `shldq` as a shift at `i128` does. A number below `1`,
zeros and subnormals among them, gives `0`. `fptosi` negates the pair
when the sign bit is set. An exponent too large for `iN` shifts by a
count that the processor masks, and gives some value, which refines
the poison of the source. No call is made.

M1 has no floating-point exceptions, so no op looks at MXCSR's flags.
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.lower.farith import format
from monk_x86_64.width import PAIR, Class


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it converts a float to an
    integer."""
    if name == "fptosi":
        return fptosi
    if name == "fptoui":
        return fptoui
    return None


def fptosi(mut cx: Cx, op: Op) raises Unlowered:
    """`%i: i32 = fptosi %f`."""
    convert(cx, op, True)


def fptoui(mut cx: Cx, op: Op) raises Unlowered:
    """`%u: i64 = fptoui %d`."""
    convert(cx, op, False)


def convert(mut cx: Cx, op: Op, signed: Bool) raises Unlowered:
    """Converts the float `%x` to the integer `%r`, signed when `signed`."""
    if len(op.operands) != 1 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes one operand and defines one value")
        )
    ref x = op.operands[0]
    ref r = op.results[0]
    var f = format(cx, op, x)
    var mov = f.mov
    var suffix = f.suffix
    if cx.class_(r.name) == Class.Sse:
        raise Unlowered.why(String(op.name, " converts a float to an integer"))
    var n = cx.width(r.name)
    var sx = cx.slot(x)
    cx.asm.ins(mov, String(sx, ", %xmm0"))
    if n == PAIR:
        if suffix == "ss":
            cx.asm.ins("cvtss2sd", "%xmm0, %xmm0")
        pair(cx, signed)
        cx.store_pair(r.name, Reg.Rax, Reg.Rdx)
        return
    var cvt = String("cvtt", suffix, "2siq")
    if signed or n < 64:
        cx.asm.ins(cvt, "%xmm0, %rax")
    else:
        unsigned64(cx, suffix, cvt)
    cx.store(r.name, Reg.Rax)


def unsigned64(mut cx: Cx, suffix: String, cvt: String):
    """Converts the float in `%xmm0`, of the format of `suffix`, to an
    unsigned 64-bit integer in `%rax`. It clobbers `%rcx` and `%xmm1`."""
    var big = cx.local_label()
    var done = cx.local_label()
    # 2^63 in %xmm1.
    if suffix == "ss":
        cx.asm.ins("movl", "$0x5f000000, %ecx")
        cx.asm.ins("movd", "%ecx, %xmm1")
    else:
        cx.asm.ins("movabsq", "$0x43e0000000000000, %rcx")
        cx.asm.ins("movq", "%rcx, %xmm1")
    cx.asm.ins(String("ucomi", suffix), "%xmm1, %xmm0")
    cx.asm.ins("jae", big)
    cx.asm.ins(cvt, "%xmm0, %rax")
    cx.asm.ins("jmp", done)
    cx.asm.label(big)
    cx.asm.ins(String("sub", suffix), "%xmm1, %xmm0")
    cx.asm.ins(cvt, "%xmm0, %rax")
    cx.asm.ins("btcq", "$63, %rax")
    cx.asm.label(done)


def pair(mut cx: Cx, signed: Bool):
    """Converts the `f64` in `%xmm0` to an `i128` in `%rdx:%rax`, signed
    when `signed`. It clobbers `%rcx` and `%r8`."""
    var left = cx.local_label()
    var end = cx.local_label()
    cx.asm.ins("movq", "%xmm0, %rax")
    cx.asm.ins("movq", "%rax, %r8")
    # %ecx: the exponent, biased, less the bias and the 52 bits of the
    # mantissa, so the number is the mantissa times 2^%ecx.
    cx.asm.ins("movq", "%rax, %rcx")
    cx.asm.ins("shrq", "$52, %rcx")
    cx.asm.ins("andl", "$0x7ff, %ecx")
    cx.asm.ins("subl", "$1075, %ecx")
    # %rax: the mantissa with its hidden bit.
    cx.asm.ins("movabsq", "$0x000fffffffffffff, %rdx")
    cx.asm.ins("andq", "%rdx, %rax")
    cx.asm.ins("btsq", "$52, %rax")
    cx.asm.ins("xorl", "%edx, %edx")
    cx.asm.ins("testl", "%ecx, %ecx")
    cx.asm.ins("jns", left)
    # A shift right by more than 63 leaves nothing: %rdx is zero.
    cx.asm.ins("negl", "%ecx")
    cx.asm.ins("shrq", "%cl, %rax")
    cx.asm.ins("cmpl", "$63, %ecx")
    cx.asm.ins("cmovaq", "%rdx, %rax")
    cx.asm.ins("jmp", end)
    # A shift left of 64 to 127 moves the low half into the high one, as
    # `shift_pair` in `bitwise.mojo` does; `movl` keeps the flags.
    cx.asm.label(left)
    cx.asm.ins("shldq", "%cl, %rax, %rdx")
    cx.asm.ins("shlq", "%cl, %rax")
    cx.asm.ins("testb", "$64, %cl")
    cx.asm.ins("movl", "$0, %ecx")
    cx.asm.ins("cmovneq", "%rax, %rdx")
    cx.asm.ins("cmovneq", "%rcx, %rax")
    cx.asm.label(end)
    if signed:
        var done = cx.local_label()
        cx.asm.ins("testq", "%r8, %r8")
        cx.asm.ins("jns", done)
        cx.neg_pair()
        cx.asm.label(done)
