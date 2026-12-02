"""`fpext` from `f32` to `f64` and `fptrunc` from `f64` to `f32` run
natively (pmatos/funk#241,
`docs/decisions/x86-64-backend-lowering-floats.md#conversions-between-formats`):
the port of funk's `crates/funk/tests/float_convert.rs`. Each result is
checked against the host's own conversion, Rust's `as` and Mojo's casts,
which are exact from `f32` to `f64` and round to nearest, ties to even,
from `f64` to `f32`, with an infinity past the largest finite value and a
zero of its sign below half the smallest subnormal, as `round(rne)` asks.
A NaN gives any NaN (ADR-2026-11-09-1549), so a NaN's result is checked
only to be a NaN.

The cases are the zeros, the subnormals and normals at each edge, the
largest finite values, the infinities and NaNs of either sign, the values
halfway between two `f32` values and next to them, the edges of overflow
and underflow, and random bits. Each operand is a `bitcast` of an integer
constant, so any bit pattern is a case, and each batch is one function
that returns every result, so one build and one run check many cases.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_common import Bits, build, float_bits, func, module, run
from monk_common_b import (
    as_i32,
    as_i64,
    bits32,
    bits64,
    f32_of,
    f64_of,
    is_nan32,
    is_nan64,
    pow2,
)


def f32_cases(mut bits: Bits) -> List[UInt64]:
    """The cases of `f32`, as bits."""
    var cases: List[UInt64] = [
        0,
        1,
        2,
        0x007F_FFFF,
        0x0080_0000,
        0x0080_0001,
        0x3F80_0000,
        0x3DCC_CCCD,
        0x7F7F_FFFF,
        0x7F80_0000,
        0x7F80_0001,
        0x7FC0_0000,
        0x7FFF_FFFF,
    ]
    for b in cases.copy():
        cases.append(b | 0x8000_0000)
    for _ in range(64):
        cases.append(bits.next() & 0xFFFF_FFFF)
    return cases^


def f64_cases(mut bits: Bits) -> List[UInt64]:
    """The cases of `f64`, as bits: as for `f32`, and the edges of each
    rounding into `f32`."""
    var ulp32 = pow2(-23)
    var tiny = pow2(-149)
    var big = Float64(f32_of(0x7F7F_FFFF))
    var big_half = pow2(103)
    var cases: List[UInt64] = [
        0,
        1,
        0x000F_FFFF_FFFF_FFFF,
        0x0010_0000_0000_0000,
        0x7FEF_FFFF_FFFF_FFFF,
        0x7FF0_0000_0000_0000,
        0x7FF0_0000_0000_0001,
        0x7FF8_0000_0000_0000,
        0x7FFF_FFFF_FFFF_FFFF,
        bits64(1.0),
        bits64(0.1),
        # Halfway between 1 and the next `f32`, which goes to 1; three
        # halves of an ulp, which goes up; and their neighbours.
        bits64(1.0 + ulp32 / 2.0),
        bits64(1.0 + ulp32 / 2.0) + 1,
        bits64(1.0 + ulp32 / 2.0) - 1,
        bits64(1.0 + 3.0 * ulp32 / 2.0),
        # The largest finite `f32`, halfway past it, which is an infinity,
        # and just below that, which is not.
        bits64(big),
        bits64(big + big_half),
        bits64(big + big_half) - 1,
        bits64(big + 2.0 * big_half),
        # The smallest subnormal `f32`, half of it, which goes to zero, and
        # just above half, which goes up; a subnormal halfway case.
        bits64(tiny),
        bits64(tiny / 2.0),
        bits64(tiny / 2.0) + 1,
        bits64(tiny / 4.0),
        bits64(tiny * 2.5),
        bits64(tiny * 3.5),
        # The smallest normal `f32`, and the largest subnormal plus half.
        bits64(pow2(-126)),
        bits64(pow2(-126) - tiny / 2.0),
    ]
    for b in cases.copy():
        cases.append(b | UInt64(1) << 63)
    for _ in range(64):
        cases.append(bits.next())
    # Random values in `f32`'s range, whose low bits round.
    for _ in range(64):
        var b = bits.next()
        var exp = 0x380 + (b >> 52) % 0xFF
        cases.append((b & 0x800F_FFFF_FFFF_FFFF) | exp << 52)
    return cases^


def host(src: String, b: UInt64) -> UInt64:
    """The host's conversion of `b` from `src` to the other format."""
    if src == "f32":
        return bits64(Float64(f32_of(b)))
    return bits32(Float32(f64_of(b)))


def is_nan(ty: String, b: UInt64) -> Bool:
    """Whether the bits `b` of `ty` are a NaN."""
    if ty == "f32":
        return is_nan32(b)
    return is_nan64(b)


def check(op: String, src: String, to: String, cases: List[UInt64]) raises:
    """Converts each case with `op` from `src` to `to` natively, in batches
    of 64, and checks each result against the host."""
    var bits = "i64"
    var attr = " round(rne)"
    if src == "f32":
        bits = "i32"
        attr = ""
    var funcs = List[String]()
    var names = List[String]()
    var batches = List[List[UInt64]]()
    for start in range(0, len(cases), 64):
        var batch = List[UInt64]()
        for i in range(start, min(start + 64, len(cases))):
            batch.append(cases[i])
        var body = List[String]()
        var results = List[String]()
        var types = List[String]()
        for i in range(len(batch)):
            var b = batch[i]
            var c = as_i32(b) if src == "f32" else as_i64(b)
            body.append(String("%b", i, ": ", bits, " = const ", c))
            body.append(String("%c", i, ": ", src, " = bitcast %b", i))
            body.append(String("%r", i, ": ", to, " = ", op, attr, " %c", i))
            results.append(String("%r", i))
            types.append(to)
        body.append(String("ret ", String(", ").join(results)))
        var name = String("b", len(names))
        funcs.append(func(name, "", String(", ").join(types), body))
        names.append(name)
        batches.append(batch^)
    var exe = build(op, module(funcs))
    var mask = UInt64(0xFFFF_FFFF) if to == "f32" else UInt64.max
    for n in range(len(names)):
        var ran = run(exe, [String("@", names[n])])
        assert_equal(ran.status, 0, String(ran.stdout, ran.stderr))
        var got = float_bits(ran.stdout, mask)
        ref batch = batches[n]
        assert_equal(len(got), len(batch), ran.stdout)
        for i in range(len(batch)):
            var b = batch[i]
            var g = got[i]
            if is_nan(src, b):
                assert_true(
                    is_nan(to, g),
                    String(
                        op,
                        " of ",
                        src,
                        " ",
                        hex(b),
                        " gave ",
                        hex(g),
                        ", not a NaN",
                    ),
                )
            else:
                assert_equal(
                    g,
                    host(src, b),
                    String(op, " of ", src, " ", hex(b), " to ", to),
                )


def test_fpext_from_f32_to_f64_is_exact() raises:
    var bits = Bits(0x2412)
    check("fpext", "f32", "f64", f32_cases(bits))


def test_fptrunc_from_f64_to_f32_rounds_as_the_host_does() raises:
    var bits = Bits(0x2412)
    check("fptrunc", "f64", "f32", f64_cases(bits))


def test_the_host_rounds_the_edges_to_nearest_even() raises:
    """The host rounds the edges as `round(rne)` asks, so the cases check
    what they say."""
    var ulp32 = pow2(-23)
    var tiny = pow2(-149)
    assert_equal(host("f64", bits64(1.0 + ulp32 / 2.0)), 0x3F80_0000)
    assert_equal(host("f64", bits64(1.0 + 3.0 * ulp32 / 2.0)), 0x3F80_0002)
    assert_equal(host("f64", bits64(tiny / 2.0)), 0)
    assert_equal(host("f64", bits64(tiny / 2.0) + 1), 1)
    assert_equal(host("f64", bits64(-tiny / 2.0)), 0x8000_0000)
    var past = bits64(Float64(f32_of(0x7F7F_FFFF)) + pow2(103))
    assert_equal(host("f64", past), 0x7F80_0000)
    assert_equal(host("f64", past - 1), 0x7F7F_FFFF)
    assert_equal(host("f32", 1), bits64(tiny))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
