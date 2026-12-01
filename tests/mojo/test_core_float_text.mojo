"""Tests of the spelling of float constants against Mojo's own `Float64`
and `Float32`, whose writer gives the shortest decimal that reads back and
whose `atof` rounds to nearest even. Of two shortest decimals equally near
the value, Mojo may write either, and koan the one with an even last digit.
The shared cases of `tests/dialects/float-text.cases` check every format.
The port of funk's `dialects/core/float_text/tests.rs` and of the test of
`float_text/big.rs`.
"""

from std.memory import bitcast
from std.testing import assert_equal, assert_false, assert_true, TestSuite
from std.utils.numerics import isfinite, isinf

from monk_ir.dialects.core.float_text import (
    Format,
    float_constant,
    layout,
    parse_i64,
    read_float,
    spell_float,
)
from monk_ir.dialects.core.float_text_big import Big
from monk_ir.generate.rng import Rng


def test_arithmetic_agrees_with_u128() raises:
    var a = Big.from_u128(123_456_789_012_345_678_901_234_567)
    var b = Big.from_u128(987_654_321)
    assert_equal(
        a.add(b).to_u128().value(), UInt128(123_456_789_012_345_679_888_888_888)
    )
    assert_equal(
        a.sub(b).to_u128().value(), UInt128(123_456_789_012_345_677_913_580_246)
    )
    var qr = a.div_rem(b)
    assert_equal(
        qr[0].to_u128().value(),
        UInt128(123_456_789_012_345_678_901_234_567) // 987_654_321,
    )
    assert_equal(
        qr[1].to_u128().value(),
        UInt128(123_456_789_012_345_678_901_234_567) % 987_654_321,
    )
    assert_equal(b.shl(40).to_u128().value(), UInt128(987_654_321) << 40)
    assert_equal(b.mul(b).to_u128().value(), UInt128(987_654_321) * 987_654_321)
    assert_equal(a.mul(Big.zero()), Big.zero())
    assert_equal(b.mul_pow10(20).to_digits(), "98765432100000000000000000000")
    assert_equal(Big.from_digits("000123").to_u128().value(), UInt128(123))
    assert_equal(Big.zero().to_digits(), "0")
    assert_true(a > b and Big.from_u128(4).is_even() and not b.is_even())


def std_spelling(text: String) raises -> String:
    """Mojo's shortest decimal `text` of a value, in the layout of a float
    constant."""
    var neg = text.startswith("-")
    var body = text[byte=1:] if neg else text[byte=0:]
    var mantissa = body
    var exp = 0
    var at_e = body.find("e")
    if at_e:
        mantissa = body[byte = : at_e.value()]
        exp = parse_i64(body[byte = at_e.value() + 1 :]).value()
    var digits = String()
    var frac = 0
    var seen_dot = False
    for c in mantissa.as_bytes():
        if c == 46:
            seen_dot = True
            continue
        digits += String(chr(Int(c)))
        if seen_dot:
            frac += 1
    return layout(neg, Big.from_digits(digits), exp - frac)


def above_binary(text: String, x: Float64) raises -> Int:
    """-1, 0 or 1 as the magnitude of the decimal `text` is below, equal to
    or above `x`, a positive finite `Float64`, compared exactly."""
    var body = text[byte=1:] if text.startswith("-") else text[byte=0:]
    var mantissa = body
    var k = 0
    var at_e = body.find("e")
    if at_e:
        mantissa = body[byte = : at_e.value()]
        k = parse_i64(body[byte = at_e.value() + 1 :]).value()
    var digits = String()
    var seen_dot = False
    for c in mantissa.as_bytes():
        if c == 46:
            seen_dot = True
            continue
        digits += String(chr(Int(c)))
        if seen_dot:
            k -= 1
    var bits = bitcast[DType.uint64](x)
    var field = Int((bits >> 52) & 0x7FF)
    var mant = bits & ((UInt64(1) << 52) - 1)
    var q = -1074
    if field > 0:
        mant |= UInt64(1) << 52
        q = field - 1075
    var lhs = (
        Big.from_digits(digits)
        .mul_pow10(UInt64(max(k, 0)))
        .shl(UInt64(max(-q, 0)))
    )
    var rhs = (
        Big.from_u128(UInt128(mant))
        .shl(UInt64(max(q, 0)))
        .mul_pow10(UInt64(max(-k, 0)))
    )
    return lhs.cmp(rhs)


def f32_bits(text: String) raises -> UInt32:
    """The bits of the `Float32` nearest the decimal `text`, rounding to
    nearest even, as Rust's `parse::<f32>` reads it. Mojo reads only
    `Float64`, and narrowing that rounds the same way unless the `Float64`
    lies exactly halfway between two `Float32`: then the decimal itself,
    compared exactly with that midpoint, picks between them."""
    var x64 = atof(text)
    var x = Float32(x64)
    var a = abs(x64)
    var r = abs(x)
    if Float64(r) == a:
        return bitcast[DType.uint32](x)
    var rb = bitcast[DType.uint32](r)
    var other = bitcast[DType.float32](rb - 1 if Float64(r) > a else rb + 1)
    var mid: Float64
    if isinf(r) or isinf(other):
        mid = (
            Float64(bitcast[DType.float32](UInt32(0x7F7FFFFF)))
            + Float64(2.0) ** 103
        )
    else:
        mid = (Float64(r) + Float64(other)) / 2
    if a != mid:
        return bitcast[DType.uint32](x)
    var order = above_binary(text, mid)
    if order == 0:
        return bitcast[DType.uint32](x)
    var lo = min(r, other)
    var hi = max(r, other)
    var pick = bitcast[DType.uint32](hi if order > 0 else lo)
    if text.startswith("-"):
        pick |= UInt32(1) << 31
    return pick


def hex16(b: UInt64) -> String:
    """`0x` and `b` in 16 lowercase hexadecimal digits."""
    var h = String(hex(b, prefix=""))
    return String("0x", String("0") * (16 - h.byte_length()), h)


def test_spellings_are_rusts_shortest_decimals() raises:
    var rng = Rng(1438)
    for _ in range(3000):
        var b = rng.next_u64()
        var x = bitcast[DType.float64](b)
        var s = spell_float(11, 52, UInt128(b))
        if isfinite(x):
            if x != 0.0:
                same_or_even_tie(s, std_spelling(String(x)))
            assert_equal(bitcast[DType.uint64](atof(s)), b, s)
        else:
            assert_equal(s, hex16(b))
        assert_equal(float_constant(11, 52, s).value(), UInt128(b))
        var b32 = UInt32(b & 0xFFFFFFFF)
        var x32 = bitcast[DType.float32](b32)
        var s32 = spell_float(8, 23, UInt128(b32))
        if isfinite(x32):
            assert_equal(f32_bits(s32), b32, s32)
            if x32 != 0.0:
                same_or_even_tie(s32, std_spelling(String(x32)))
        assert_equal(float_constant(8, 23, s32).value(), UInt128(b32))


def mantissa_digits(s: String) -> List[Byte]:
    """The digits of `s` before its `e`, if any."""
    var m = s
    var at_e = s.find("e")
    if at_e:
        m = String(s[byte = : at_e.value()])
    var out = List[Byte]()
    for c in m.as_bytes():
        if c >= 48 and c <= 57:
            out.append(c)
    return out^


def same_or_even_tie(ours: String, theirs: String) raises:
    """Koan's spelling `ours` is Mojo's `theirs`, or as short, ending in an
    even digit where Mojo's ends in an odd one: the other of a tie."""
    if ours == theirs:
        return
    var a = mantissa_digits(ours)
    var b = mantissa_digits(theirs)
    assert_equal(len(a), len(b), String(ours, " and ", theirs))
    assert_true(
        len(a) > 0 and a[len(a) - 1] % 2 == 0, String(ours, " and ", theirs)
    )


def test_reading_rounds_to_nearest_even_as_rust_does() raises:
    var rng = Rng(229)
    for _ in range(3000):
        var count = 1 + rng.below(30)
        var digits = String()
        for _ in range(count):
            digits += String(chr(48 + Int(rng.below(10))))
        var exp = Int(rng.below(700)) - 350
        var d = Big.from_digits(digits)
        var text = String(digits, "e", exp)
        var want = bitcast[DType.uint64](atof(text))
        assert_equal(Format(11, 52).read(False, d, exp), UInt128(want), text)
        var want32 = f32_bits(text)
        assert_equal(Format(8, 23).read(False, d, exp), UInt128(want32), text)


def fails(e: UInt32, m: UInt32, s: String) -> Bool:
    """Whether `float_constant` raises for `s` at `float<e,m>`."""
    try:
        _ = float_constant(e, m, s)
        return False
    except:
        return True


def test_only_the_one_spelling_decodes() raises:
    assert_equal(float_constant(8, 23, "1.0").value(), UInt128(0x3F80_0000))
    assert_equal(
        float_constant(8, 23, "0x7fc00000").value(), UInt128(0x7FC0_0000)
    )
    var bad: List[String] = [
        "1.00",
        "1.0e0",
        "0x3f800000",
        "0x7fc0000",
        "1.0e39",
        "1.0e10000",
        "10000000000000000.0",
    ]
    for s in bad:
        assert_true(fails(8, 23, s), s)
    assert_true(fails(16, 3, "0.0"))
    assert_equal(float_constant(16, 3, "0x00000").value(), UInt128(0))
    assert_equal(float_constant(1, 1, "0x7").value(), UInt128(7))
    assert_true(fails(1, 1, "0x8"))
    var wide = String("0x", String("0") * 250)
    assert_false(Bool(float_constant(900, 99, wide)))
    assert_true(not fails(900, 99, wide))
    assert_equal(spell_float(5, 10, 0x7BFF), "65500.0")
    assert_equal(spell_float(15, 112, 1), "6.0e-4966")


def test_the_reader_takes_any_exponent_and_every_f128_bit_pattern() raises:
    var min = "1.0e-9223372036854775808"
    assert_true(fails(8, 23, min))
    assert_false(Bool(read_float(8, 23, min)))
    var one = "0x3fff0000000000000000000000000000"
    assert_equal(read_float(15, 112, one).value(), UInt128(0x3FFF) << 112)
    assert_equal(
        read_float(15, 112, "0xffff8000000000000000000000000000").value(),
        UInt128(0xFFFF8) << 108,
    )
    assert_equal(float_constant(15, 112, "1.0").value(), UInt128(0x3FFF) << 112)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
