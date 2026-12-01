"""Conversions from integers to floats: `sitofp` and `uitofp`
(`dialects/core/int_to_float.mojo` in `monk_ir`;
`docs/decisions/x86-64-backend-lowering-floats.md#conversions-from-integers`),
from `i1` to `i128` to `f32` and `f64`.

SSE2's `cvtsi2ssq` and `cvtsi2sdq` convert a signed 64-bit integer,
rounded as MXCSR says, and its default mode is round to nearest even, as
`round(rne)` asks. So an operand of at most 64 bits is extended to 64,
by sign for `sitofp` and by zero for `uitofp`
(`docs/decisions/x86-64-backend.md#values-and-widths`), and converted
with one instruction. An unsigned value below `2^63` is a signed value
too.

An unsigned 64-bit value of `2^63` or more is halved first, with the bit
it drops ORed back into its lowest bit: the halved value has 63 bits,
more than the 24 or 53 that the result keeps and the one below them that
rounding reads, so its lowest bit records only whether anything below
was set. It converts, rounded once, and adding the result to itself
doubles it exactly.

An `i128` has no instruction. `sitofp` takes the magnitude of a negative
operand, converts it as unsigned and flips the sign bit of the result. An
unsigned value below `2^64` converts as above; any other is shifted left
until the high half's top bit is set, the high half keeps the bits that
matter, and its lowest bit records whether the low half has any set. It
is halved and converted as above, and the result, rounded once, is
multiplied by the power of two that the shifts took off, which is exact
unless it overflows, and then gives the infinity that rounding to nearest
gives. No call is made.

The result goes to its slot with `movq`, so the bits of an `f32` slot
above its 32 are unspecified. M1 has no floating-point exceptions, so no
op looks at MXCSR's flags.
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.width import PAIR, Class, Ext, extend


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it converts an integer to a
    float."""
    if name == "sitofp":
        return sitofp
    if name == "uitofp":
        return uitofp
    return None


def sitofp(mut cx: Cx, op: Op) raises Unlowered:
    """`%f: f32 = sitofp round(rne) %i`."""
    convert(cx, op, True)


def uitofp(mut cx: Cx, op: Op) raises Unlowered:
    """`%f: f64 = uitofp round(rne) %i`."""
    convert(cx, op, False)


@fieldwise_init
struct Format(Copyable, Movable):
    """The result's format: its width, the suffix of its SSE instructions,
    `ss` or `sd`, the conversion from a 64-bit integer, and the bits of its
    mantissa and its exponent bias, from which a power of two is built."""

    var bits: UInt32
    """The format's width."""
    var suffix: String
    """The suffix of its SSE instructions, `ss` or `sd`."""
    var cvt: String
    """The conversion from a 64-bit integer."""
    var mantissa: UInt32
    """The bits of its mantissa."""
    var bias: UInt32
    """Its exponent bias."""


def convert(mut cx: Cx, op: Op, signed: Bool) raises Unlowered:
    """Converts the integer `%x` to the float `%r`, reading `%x` as signed
    when `signed`."""
    if len(op.operands) != 1 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes one operand and defines one value")
        )
    ref x = op.operands[0]
    ref r = op.results[0]
    if cx.class_(r.name) != Class.Sse or cx.class_(x) == Class.Sse:
        raise Unlowered.why(String(op.name, " converts an integer to a float"))
    var w = cx.width(r.name)
    var f: Format
    if w == 32:
        f = Format(32, "ss", "cvtsi2ssq", 23, 127)
    elif w == 64:
        f = Format(64, "sd", "cvtsi2sdq", 52, 1023)
    else:
        raise Unlowered.why(
            String(op.name, " gives f32 or f64, not ", w, " bits")
        )
    var n = cx.width(x)
    if n == PAIR:
        cx.load_pair(Reg.Rax, Reg.Rdx, x)
        pair(cx, f, signed)
    else:
        cx.load(Reg.Rax, x)
        var ext = Ext.Sign if signed else Ext.Zero
        extend(cx.asm, ext, n, Reg.Rax)
        if signed or n < 64:
            cx.asm.ins(f.cvt, "%rax, %xmm0")
        else:
            var done = cx.local_label()
            unsigned64(cx, f, done)
            cx.asm.label(done)
    var sr = cx.slot(r.name)
    cx.asm.ins("movq", String("%xmm0, ", sr))


def unsigned64(mut cx: Cx, f: Format, done: String):
    """Converts the unsigned 64-bit value in `%rax` into `%xmm0`, and goes on
    at `done`, which follows its code unless the caller jumps there. It
    clobbers `%rax` and `%rcx`."""
    var half = cx.local_label()
    cx.asm.ins("testq", "%rax, %rax")
    cx.asm.ins("js", half)
    cx.asm.ins(f.cvt, "%rax, %xmm0")
    cx.asm.ins("jmp", done)
    cx.asm.label(half)
    halve_and_convert(cx, f, Reg.Rax, Reg.Rcx)
    cx.asm.ins(String("add", f.suffix), "%xmm0, %xmm0")


def halve_and_convert(mut cx: Cx, f: Format, top: Reg, scratch: Reg):
    """Converts `top / 2`, with the bit that the halving drops ORed into the
    lowest bit, into `%xmm0`. `top` holds an unsigned value whose top bit is
    set; the halved value goes through `scratch`, and both are clobbered."""
    var t = top.q()
    var s = scratch.q()
    cx.asm.ins("movq", String(t, ", ", s))
    cx.asm.ins("shrq", String("$1, ", s))
    cx.asm.ins("andl", String("$1, ", top.at(32)))
    cx.asm.ins("orq", String(t, ", ", s))
    cx.asm.ins(f.cvt, String(s, ", %xmm0"))


def pair(mut cx: Cx, f: Format, signed: Bool):
    """Converts the `i128` in `%rdx:%rax`, signed when `signed`, into
    `%xmm0`. It clobbers `%rax`, `%rcx`, `%rdx`, `%r8` and `%xmm1`."""
    var done = cx.local_label()
    var big = cx.local_label()
    if signed:
        # The sign stays in %r8; a negative value becomes its magnitude.
        var positive = cx.local_label()
        cx.asm.ins("movq", "%rdx, %r8")
        cx.asm.ins("testq", "%rdx, %rdx")
        cx.asm.ins("jns", positive)
        cx.neg_pair()
        cx.asm.label(positive)
    cx.asm.ins("testq", "%rdx, %rdx")
    cx.asm.ins("jnz", big)
    unsigned64(cx, f, done)
    cx.asm.ins("jmp", done)
    cx.asm.label(big)
    # %cl: the leading zeros of the high half, which the shifts take off.
    cx.asm.ins("bsrq", "%rdx, %rcx")
    cx.asm.ins("xorl", "$63, %ecx")
    cx.asm.ins("shldq", "%cl, %rax, %rdx")
    cx.asm.ins("shlq", "%cl, %rax")
    # The low half's bits, as one bit: 1 when any is set.
    cx.asm.ins("negq", "%rax")
    cx.asm.ins("sbbq", "%rax, %rax")
    cx.asm.ins("andl", "$1, %eax")
    cx.asm.ins("orq", "%rax, %rdx")
    halve_and_convert(cx, f, Reg.Rdx, Reg.Rax)
    # The value is the converted one times 2^(65 - %cl): build that power
    # of two's bits in %rcx, and multiply.
    cx.asm.ins("negl", "%ecx")
    cx.asm.ins("addl", String("$", f.bias + 65, ", %ecx"))
    cx.asm.ins("shlq", String("$", f.mantissa, ", %rcx"))
    cx.asm.ins("movq", "%rcx, %xmm1")
    cx.asm.ins(String("mul", f.suffix), "%xmm1, %xmm0")
    cx.asm.label(done)
    if signed:
        var end = cx.local_label()
        cx.asm.ins("testq", "%r8, %r8")
        cx.asm.ins("jns", end)
        cx.asm.ins("movq", "%xmm0, %rax")
        cx.asm.ins("btcq", String("$", f.bits - 1, ", %rax"))
        cx.asm.ins("movq", "%rax, %xmm0")
        cx.asm.label(end)
