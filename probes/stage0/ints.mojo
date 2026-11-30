from std.testing import assert_equal, assert_true, assert_false, TestSuite


def test_u128_wrapping() raises:
    var a = UInt128(0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF)
    assert_equal(a + 1, UInt128(0))
    var b = UInt128(1) << 127
    assert_equal(b * 2, UInt128(0))
    assert_equal(String(UInt128(1) << 100), "1267650600228229401496703205376")


def test_i128() raises:
    var m = Int128(-1) << 127
    assert_equal(String(m), "-170141183460469231731687303715884105728")
    assert_equal(m >> 126, Int128(-2))


def test_odd_width_mask() raises:
    # i37: wrap by masking, sign-extend by shifting
    comptime W = 37
    var mask = (UInt128(1) << W) - 1
    var x = (UInt128(1) << 36) + 5
    var y = (x * 2) & mask
    assert_equal(y, UInt128(10))
    var sx = Int128(x << (128 - W)) >> (128 - W)
    assert_equal(sx, -(Int128(1) << 36) + 5)


def test_overflow_manual() raises:
    # no add_with_overflow in 1.2.0: detect it by comparison
    var a = UInt64(0xFFFF_FFFF_FFFF_FFFF)
    var s = a + 1
    assert_true(s < a)
    var hi = UInt128(UInt64(1 << 40)) * UInt128(UInt64(1 << 30))
    assert_true(hi > UInt128(UInt64.max))


def test_div_rem() raises:
    assert_equal(Int64(-7) // 2, -4)  # floor division
    assert_equal(Int64(-7) % 2, 1)
    # truncating division, as Rust and x86 idiv do
    var t = Int64(-7)
    var q = -((-t) // 2) if t < 0 else t // 2
    assert_equal(q, -3)


def test_shifts_and_bits() raises:
    assert_equal(UInt128(1) << 127 >> 127, UInt128(1))
    from std.bit import count_leading_zeros, pop_count

    assert_equal(count_leading_zeros(UInt128(1)), UInt128(127))
    assert_equal(pop_count(UInt64(0xFF)), UInt64(8))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
