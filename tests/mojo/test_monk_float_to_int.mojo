"""`fptosi` and `fptoui` run natively from `f32` and `f64` to `i1`, `i8`,
`i16`, `i32`, `i64` and `i128` (pmatos/funk#241,
`docs/decisions/x86-64-backend-lowering-floats.md#conversions-to-integers`):
the port of funk's `crates/funk/tests/float_to_int.rs`. Each truncates
toward zero (the human's ruling of 2026-11-12 on pmatos/funk#354).

Where the source gives an integer, the native result must be it: the
host's `trunc` of the float, which is exact, read as an integer. Where the
source gives poison, an integer that `iN` does not hold, an infinity or a
NaN, any value of `iN` refines it (ADR-2026-10-30-2248), so the run must
only print one. Rust's `as` saturates there and sends a NaN to `0`, which
is one such value, so it is not compared.

The cases are the zeros, the smallest subnormal, the values just below and
above `1`, fractions such as `2.7`, each power of two that bounds a width
with the floats next to it, the largest finite value, the infinities and
NaNs, each of either sign, and random values whose exponents span every
width. Each operand is a `bitcast` of an integer constant, so any bit
pattern is a case, and each batch is one function that returns every
result, so one build and one run check many cases.
"""

from std.math import isfinite, trunc
from std.testing import TestSuite, assert_equal, assert_true

from monk_common import (
    Bits,
    build,
    json_values,
    module,
    parse_signed,
    returning,
    run_func,
    spell,
    wrap,
)
from monk_common_b import (
    as_i32,
    as_i64,
    bits32,
    bits64,
    f32_of,
    f64_of,
    opt,
    pow2,
    signed,
)

comptime WIDTHS: List[UInt32] = [1, 8, 16, 32, 64, 128]
"""The widths the backend lowers."""


@fieldwise_init
struct Format(ImplicitlyCopyable):
    """A float format the backend lowers: its name, the integer type of its
    bits, its width and the bits of its mantissa."""

    var name: StaticString
    var bits_type: StaticString
    var bits: UInt64
    var mantissa: UInt64

    def value(self, b: UInt64) -> Float64:
        """The float with the bits `b`, as an `f64`, which holds it
        exactly."""
        if self.bits == 32:
            return Float64(f32_of(b))
        return f64_of(b)

    def bits_of(self, x: Float64) -> UInt64:
        """The bits of `x`, rounded into the format."""
        if self.bits == 32:
            return bits32(Float32(x))
        return bits64(x)

    def constant(self, b: UInt64) -> Int64:
        """The bits of the format's integer type that hold the float `b`, as
        a constant of it."""
        if self.bits == 32:
            return as_i32(b)
        return as_i64(b)


comptime F32 = Format("f32", "i32", 32, 23)
comptime F64 = Format("f64", "i64", 64, 52)


def cases(f: Format, mut bits: Bits) -> List[UInt64]:
    """The cases of `f`, as bits."""
    var base: List[Float64] = [
        0.0,
        0.5,
        0.9999999,
        1.0,
        1.5,
        2.7,
        3.0,
        255.9,
        Float64(f32_of(0x7F7F_FFFF)),
        f64_of(0x7FEF_FFFF_FFFF_FFFF),
        f64_of(0x7FF0_0000_0000_0000),
        f64_of(0x7FF8_0000_0000_0000),
    ]
    for k in [1, 7, 8, 15, 16, 31, 32, 52, 53, 63, 64, 100, 127, 128]:
        base.append(pow2(k))
    var sign = UInt64(1) << (f.bits - 1)
    # The smallest subnormal, and a quiet NaN with a payload.
    var nan = UInt64(0x7FC0_0001) if f.bits == 32 else 0x7FF8_0000_0000_0001
    var vs: List[UInt64] = [1, nan]
    for x in base:
        var b = f.bits_of(x)
        # The float itself and the two next to it, of the same sign.
        vs.extend([b, (b - 1) & (sign - 1), b + 1])
    for b in vs.copy():
        vs.append(b | sign)
    # Random values: an exponent from -2 to 130, or to `f32`'s largest,
    # any mantissa and either sign.
    var bias = (UInt64(1) << (f.bits - 2 - f.mantissa)) - 1
    var span = UInt64(130) if f.bits == 32 else 133
    for _ in range(96):
        var r = bits.next()
        var exp = bias - 2 + (r >> 32) % span
        var mantissa = r & ((UInt64(1) << f.mantissa) - 1)
        vs.append((((r >> 31) & 1) * sign) | (exp << f.mantissa) | mantissa)
    var mask = UInt64.max >> (64 - f.bits)
    var masked = List[UInt64]()
    for b in vs:
        masked.append(b & mask)
    sort(masked)
    var unique = List[UInt64]()
    for b in masked:
        if len(unique) == 0 or unique[len(unique) - 1] != b:
            unique.append(b)
    return unique^


def source(x: Float64, w: UInt32, is_signed: Bool) -> Optional[Int128]:
    """The integer that the source gives for the float `x` at `iW`, signed
    when `is_signed`, read as a signed value of `iW`: `x` truncated toward
    zero when `iW` holds it, and none where the source gives poison."""
    if not isfinite(x):
        return None
    var t = trunc(x)
    var top = pow2(Int(w))
    if is_signed:
        if t >= -top / 2.0 and t < top / 2.0:
            return t.cast[DType.int128]()
        return None
    if t >= 0.0 and t < top:
        var u = t.cast[DType.uint128]()
        if w == 128:
            return signed(u)
        return wrap(w, signed(u))
    return None


@fieldwise_init
struct Batch(Copyable, Movable):
    """The cases of one function: its name, the width it converts to and
    the bits of each float."""

    var name: String
    var w: UInt32
    var bs: List[UInt64]


def check(f: Format, op: String) raises:
    """Converts each case of `f` to each width with `op` natively, in
    batches of 64, and checks each result where the source gives one."""
    var is_signed = op == "fptosi"
    var bits = Bits(0x2414)
    var cs = cases(f, bits)
    var funcs = List[String]()
    var batches = List[Batch]()
    for w in materialize[WIDTHS]():
        for start in range(0, len(cs), 64):
            var batch = List[UInt64]()
            for i in range(start, min(start + 64, len(cs))):
                batch.append(cs[i])
            var body = List[String]()
            for i in range(len(batch)):
                var c = f.constant(batch[i])
                body.append(String("%b", i, ": ", f.bits_type, " = const ", c))
                body.append(String("%c", i, ": ", f.name, " = bitcast %b", i))
                body.append(String("%r", i, ": i", w, " = ", op, " %c", i))
            var name = String("i", w, "_", start // 64)
            funcs.append(returning(name, body^, String("i", w), len(batch)))
            batches.append(Batch(name, w, batch^))
    var exe = build(String(op, "-", f.name), module(funcs))
    for b in batches:
        var stdout = run_func(exe, b.name)
        var got = json_values(stdout)
        assert_equal(len(got), len(b.bs), stdout)
        var w = b.w
        for i in range(len(b.bs)):
            var g = got[i]
            var why = String(op, " of ", f.name, " ", hex(b.bs[i]), " to i", w)
            if case .Some(v) = source(f.value(b.bs[i]), w, is_signed):
                assert_equal(g, spell(w, v), why)
            elif w == 1:
                assert_true(g == "true" or g == "false", g)
            else:
                assert_true(Bool(parse_signed(g, 128)), String(why, ": ", g))


def test_fptosi_from_f32_truncates_toward_zero() raises:
    check(F32, "fptosi")


def test_fptosi_from_f64_truncates_toward_zero() raises:
    check(F64, "fptosi")


def test_fptoui_from_f32_truncates_toward_zero() raises:
    check(F32, "fptoui")


def test_fptoui_from_f64_truncates_toward_zero() raises:
    check(F64, "fptoui")


def same(got: Optional[Int128], want: Optional[Int128]) raises:
    """Checks that `got` is `want`."""
    assert_true(got == want, String(opt(got), " != ", opt(want)))


def test_the_cases_reach_every_edge() raises:
    """The cases reach every path of the lowering and both sides of every
    range: an unsigned `i64` of `2^63` or more, an `i128` shifted left
    past its low half, `-2^127`, and the values just inside and just
    outside each width."""
    var bits = Bits(0x2414)
    var c64 = cases(F64, bits)
    assert_true(bits64(pow2(63)) in c64 and bits64(-pow2(127)) in c64)
    assert_true(bits64(pow2(100)) in c64)
    assert_true(bits64(pow2(64)) - 1 in c64)
    assert_true(bits64(-0.5) in c64 and bits64(2.7) in c64)
    assert_true(bits64(-2.7) in c64)
    var none = Optional[Int128]()
    same(source(2.7, 32, True), Int128(2))
    same(source(-2.7, 32, True), Int128(-2))
    same(source(-0.5, 8, False), Int128(0))
    same(source(-1.0, 8, False), none)
    same(source(pow2(31), 32, True), none)
    same(source(-pow2(31), 32, True), Int128(0) - (Int128(1) << 31))
    same(source(pow2(31), 32, False), Int128(0) - (Int128(1) << 31))
    same(source(-1.0, 1, True), Int128(-1))
    same(source(1.0, 1, True), none)
    same(source(f64_of(0x7FF8_0000_0000_0000), 64, False), none)
    var below = f64_of(bits64(pow2(128)) - 1)
    same(source(below, 128, False), signed(below.cast[DType.uint128]()))
    same(source(pow2(128), 128, False), none)
    bits = Bits(0x2414)
    var c32 = cases(F32, bits)
    assert_true(UInt64(0x4F00_0000) in c32 and UInt64(0x4EFF_FFFF) in c32)
    assert_true(UInt64(0xCF00_0000) in c32 and UInt64(0xCF00_0001) in c32)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
