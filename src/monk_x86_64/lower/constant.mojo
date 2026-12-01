"""Constants: `const` and `poison` (`dialects/core/constant.mojo` in
`monk_ir`).

A constant is written into its slot as a 64-bit immediate: its value read
as a signed integer, so its low `N` bits are its bits. `true` is 1 and
`false` is 0. A float constant at `f32` or `f64` is a float literal
(ADR-2026-11-11-1438), read into its bits, and is written as an integer of
those bits: SSE has no immediate operands, and the slot is what an op reads
(`docs/decisions/x86-64-backend-abi.md#floats-in-sse-registers`). An
`i128` constant is two immediates, its low and its high 64 bits, one into
each of its slots
(`docs/decisions/x86-64-backend-lowering.md#lowering-i128`).

Native code holds no poison (ADR-2026-10-30-2248), and any value refines
it, so `poison` writes zero into every eightbyte of its slot: one at `i1`
to `i64`, two at `i128`. Zero is a value of every width, `false` at
`i1`, and the same on every run, so what native code gives for a poison
never depends on what a slot held before
(`docs/decisions/x86-64-backend.md#poison`).
"""

from monk_ir.dialects.core.float_text import read_float
from monk_ir.dialects.core.types import float_format
from monk_ir.ir.attr import FLOAT, INT
from monk_ir.ir.body import Op

from monk_x86_64.asm import Mem, Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.width import PAIR


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a constant."""
    if name == "const":
        return constant
    if name == "poison":
        return poison
    return None


def parse_i128(s: String) -> Optional[Int128]:
    """The `i128` that the decimal `s` writes, with an optional sign, if
    it fits: what Rust's `str::parse::<i128>` gives."""
    var b = s.as_bytes()
    var i = 0
    var negative = False
    if len(b) > 0 and (b[0] == 45 or b[0] == 43):
        negative = b[0] == 45
        i = 1
    if i == len(b):
        return None
    var limit = UInt128(1) << 127
    if not negative:
        limit -= 1
    var v: UInt128 = 0
    while i < len(b):
        var c = b[i]
        if c < 48 or c > 57:
            return None
        var d = UInt128(c - 48)
        if v > (limit - d) // 10:
            return None
        v = v * 10 + d
        i += 1
    if negative:
        return (UInt128(0) - v).cast[DType.int128]()
    return v.cast[DType.int128]()


def constant(mut cx: Cx, op: Op) raises Unlowered:
    """`%c: iN = const v`, and `%c: f32 = const v` or
    `%c: f64 = const v`."""
    if len(op.results) != 1 or len(op.attrs) != 1:
        raise Unlowered.why("const defines one value and has one attribute")
    ref result = op.results[0]
    ref value = op.attrs[0]
    var w = cx.width(result.name)
    var v: Int128
    if value.is_word("true"):
        v = 1
    elif value.is_word("false"):
        v = 0
    elif value.kind() == INT:
        var parsed = parse_i128(value.text())
        if not parsed:
            raise Unlowered.why(
                String("the constant ", value, " does not fit 128 bits")
            )
        v = parsed.value()
    elif value.kind() == FLOAT:
        var format = float_format(result.ty)
        if not format:
            raise Unlowered.why("a float literal defines a float")
        var s = value.text()
        # Verification has checked that `s` is the spelling of its bits.
        var bits = read_float(format.value()[0], format.value()[1], s)
        if not bits:
            raise Unlowered.why(String(s, " is no constant of ", result.ty))
        v = bits.value().cast[DType.int128]()
    else:
        raise Unlowered.why(
            String("the value of a const is an integer, not ", value)
        )
    var slot = cx.slot(result.name)
    # A valid constant of at most 64 bits fits an `i64`, so its low 64
    # bits are the whole of it.
    immediate(cx, slot, v.cast[DType.int64]())
    if w == PAIR:
        immediate(cx, slot.high(), (v >> 64).cast[DType.int64]())


def poison(mut cx: Cx, op: Op) raises Unlowered:
    """`%p: iN = poison`: zero in each eightbyte."""
    if len(op.results) != 1 or len(op.attrs) != 0:
        raise Unlowered.why("poison defines one value and has no attribute")
    ref result = op.results[0]
    _ = cx.width(result.name)
    for slot in cx.eightbytes(result.name):
        immediate(cx, slot, 0)


def immediate(mut cx: Cx, slot: Mem, v: Int64):
    """Writes the 64 bits `v` into `slot`: with one `movq` when they are a
    sign-extended 32-bit immediate, and through `%rax` otherwise."""
    if v >= Int64(Int32.min) and v <= Int64(Int32.max):
        cx.asm.ins("movq", String("$", v, ", ", slot))
    else:
        cx.asm.ins("movabsq", String("$", v, ", ", Reg.Rax.q()))
        cx.asm.ins("movq", String(Reg.Rax.q(), ", ", slot))
