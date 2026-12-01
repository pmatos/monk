"""Float arithmetic: `fadd`, `fsub`, `fmul`, `fdiv`, `sqrt`, `fneg`,
`fabs` and `fma` (`dialects/core/float_arith.mojo` in `monk_ir`), at
`f32` and `f64`
(`docs/decisions/x86-64-backend-lowering-floats.md#float-arithmetic`).

Each op that rounds, but `fma`, is one SSE instruction, which rounds to
nearest even, as MXCSR's default mode does and as `round(rne)` asks:
`movss` or `movsd` loads the first operand into `%xmm0`, and `addss`,
`subss`, `mulss`, `divss` or `sqrtss`, or its `sd` form at `f64`, reads
the second from its slot. Subnormal operands and results are honoured:
nothing sets MXCSR's flush-to-zero or denormals-are-zero bits.

`fneg` and `fabs` change only the sign bit, so they work on the bits in
`%rax`: `btc` flips bit 31 or 63, and `btr` clears it. That is IEEE
754's negate and abs, also on a NaN, whose result koan lets be any NaN
(ADR-2026-11-09-1549).

SSE has no fused multiply-add, and FMA3 is not in every x86-64, so
`fma` loads its operands into `%xmm0` to `%xmm2` and calls a routine of
the runtime helper `fma.s`, which the module's own object file carries,
as the one that divides at `i128` (`div.mojo`). The routine clobbers only
registers that System V lets a callee clobber, none of which holds a
value from one op to the next.

A result goes to its slot with `movq`, so the bits of an `f32` slot
above its 32 are unspecified, as an integer's are. M1 has no
floating-point exceptions, so no op looks at MXCSR's flags.
"""

from monk_ir.dialects.core.types import float_format
from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.lower.fma_s import FMA_S
from monk_x86_64.width import Class

comptime HELPER = FMA_S
"""The runtime helper: the routines that do `fma` at `f32` and `f64`, as
assembly, which `module` appends once to a module that calls one."""

comptime HELPER_STACK: UInt64 = 16
"""The bytes of stack that a call of a routine of `HELPER` uses below
the caller's `%rsp`: its return address, and the word that
`__funk_rt_fmaf` pushes or the return address of `__funk_rt_fma`'s
call of `.Lrt_fma_unpack`."""


def helper(op: Op) -> Optional[String]:
    """The routine of `HELPER` that `op` calls, if it is an `fma` at
    `f32` or `f64`."""
    if op.name != "fma":
        return None
    if len(op.results) != 1:
        return None
    var f = float_format(op.results[0].ty)
    if not f:
        return None
    var e = f.value()[0]
    var m = f.value()[1]
    if e == 8 and m == 23:
        return String("__funk_rt_fmaf")
    if e == 11 and m == 52:
        return String("__funk_rt_fma")
    return None


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is float arithmetic."""
    if name == "fadd" or name == "fsub" or name == "fmul" or name == "fdiv":
        return binary
    if name == "sqrt":
        return sqrt
    if name == "fneg":
        return fneg
    if name == "fabs":
        return fabs
    if name == "fma":
        return fma
    return None


@fieldwise_init
struct Format(Copyable, Movable):
    """The width of a float, 32 or 64, the instruction that loads it into
    an SSE register, and the suffix of its SSE instructions: `movss` and
    `ss`, or `movsd` and `sd`."""

    var width: UInt32
    """32 or 64."""
    var mov: String
    """`movss` or `movsd`."""
    var suffix: String
    """`ss` or `sd`."""


def format(cx: Cx, op: Op, name: String) raises Unlowered -> Format:
    """The width of the float `name`, 32 or 64, the instruction that loads
    it into an SSE register, and the suffix of its SSE instructions:
    `movss` and `ss`, or `movsd` and `sd`."""
    if cx.class_(name) != Class.Sse:
        raise Unlowered.why(String(op.name, " works on floats"))
    var w = cx.width(name)
    if w == 32:
        return Format(32, "movss", "ss")
    if w == 64:
        return Format(64, "movsd", "sd")
    raise Unlowered.why(
        String(op.name, " works on f32 or f64, not a value of ", w, " bits")
    )


def binary(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: f32 = fadd round(rne) %a, %b`, and `fsub`, `fmul` and `fdiv`
    likewise: `%a` in `%xmm0`, then the instruction on `%b`'s slot."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes two operands and defines one value")
        )
    ref a = op.operands[0]
    ref b = op.operands[1]
    ref r = op.results[0]
    var f = format(cx, op, a)
    var ins: String
    if op.name == "fadd":
        ins = "add"
    elif op.name == "fsub":
        ins = "sub"
    elif op.name == "fmul":
        ins = "mul"
    else:
        ins = "div"
    var sa = cx.slot(a)
    var sb = cx.slot(b)
    var sr = cx.slot(r.name)
    cx.asm.ins(f.mov, String(sa, ", %xmm0"))
    var mnemonic = String(ins, f.suffix)
    cx.asm.ins(mnemonic, String(sb, ", %xmm0"))
    cx.asm.ins("movq", String("%xmm0, ", sr))


def sqrt(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: f64 = sqrt round(rne) %a`: `sqrtss` or `sqrtsd` of `%a`'s
    slot."""
    if len(op.operands) != 1 or len(op.results) != 1:
        raise Unlowered.why("sqrt takes one operand and defines one value")
    ref a = op.operands[0]
    ref r = op.results[0]
    var f = format(cx, op, a)
    var sa = cx.slot(a)
    var sr = cx.slot(r.name)
    var mnemonic = String("sqrt", f.suffix)
    cx.asm.ins(mnemonic, String(sa, ", %xmm0"))
    cx.asm.ins("movq", String("%xmm0, ", sr))


def sign_bit(mut cx: Cx, op: Op, ins: StringSpan) raises Unlowered:
    """Applies `ins`, `btcq` or `btrq`, to the sign bit of the one operand
    of `op`, and stores the result."""
    if len(op.operands) != 1 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes one operand and defines one value")
        )
    ref a = op.operands[0]
    var f = format(cx, op, a)
    cx.load(Reg.Rax, a)
    cx.asm.ins(ins, String("$", f.width - 1, ", %rax"))
    cx.store(op.results[0].name, Reg.Rax)


def fneg(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: f32 = fneg %a`: `%a` with its sign bit flipped."""
    sign_bit(cx, op, "btcq")


def fabs(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: f32 = fabs %a`: `%a` with its sign bit cleared."""
    sign_bit(cx, op, "btrq")


def fma(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: f64 = fma round(rne) %a, %b, %c`: a call of the helper's routine
    with the operands in `%xmm0`, `%xmm1` and `%xmm2`."""
    if len(op.operands) != 3 or len(op.results) != 1:
        raise Unlowered.why("fma takes three operands and defines one value")
    var routine = helper(op)
    if not routine:
        raise Unlowered.why("fma at f32 or f64 calls the runtime helper")
    call_routine(cx, op, routine.value(), op.operands, op.results[0].name)


def call_routine(
    mut cx: Cx,
    op: Op,
    routine: String,
    operands: List[String],
    result: String,
) raises Unlowered:
    """A call of the runtime routine `routine` of floats: each of `operands`
    in `%xmm0` onwards, then the result from `%xmm0` to `result`'s slot."""
    if len(operands) == 0:
        raise Unlowered.why("a routine takes an operand")
    var f = format(cx, op, operands[0])
    for n in range(len(operands)):
        var slot = cx.slot(operands[n])
        cx.asm.ins(f.mov, String(slot, ", %xmm", n))
    cx.asm.ins("call", routine)
    var sr = cx.slot(result)
    cx.asm.ins("movq", String("%xmm0, ", sr))
