"""Tests of monk_ir.ir.int, monk_ir.ir.decimal and monk_ir.ir.ntt: the tests of
funk's `ir/int.rs`, `ir/int/decimal.rs` and `ir/int/ntt.rs`."""

from std.testing import assert_equal, assert_false, assert_true, TestSuite
from std.time import perf_counter_ns

from monk_ir.ir.decimal import cmp_pow2, pow2_digits
from monk_ir.ir.int import Integer, Nat, below_pow2_by_length
from monk_ir.ir.ntt import EPS, GENERATOR, P, add, mul, pow, reduce, square, sub
from monk_ir.generate.rng import Rng


def repeat(s: String, n: Int) -> String:
    var out = String()
    for _ in range(n):
        out += s
    return out^


def fits(s: String, width: UInt32) raises -> Bool:
    return Integer.parse(s).value().copy().fits_signed(width)


def test_only_canonical_spellings_parse() raises:
    for ok in ["0", "7", "-1", "170141183460469231731687303715884105728"]:
        assert_equal(Integer.parse(ok).value().copy().text, ok)
    for bad in ["", "-", "-0", "007", "+1", "1a", " 1", "--1"]:
        assert_false(Bool(Integer.parse(bad)), bad)


def test_decimal_conversion_round_trips() raises:
    for s in [
        "0",
        "1",
        "4294967296",
        "123456789012345678901234567890123456789",
    ]:
        assert_equal(Nat.from_decimal(s).to_decimal(), s)
    assert_equal(Nat.pow2(127).to_decimal(), String(UInt128(1) << 127))
    assert_equal(Nat.ones(64).to_decimal(), String(UInt64.max))
    assert_equal(Nat.from_u128(UInt128.max).to_decimal(), String(UInt128.max))


def test_fits_signed_checks_both_bounds() raises:
    assert_true(fits("0", 0) and not fits("1", 0) and not fits("-1", 0))
    assert_true(fits("0", 1) and fits("-1", 1) and not fits("1", 1))
    assert_true(
        fits("127", 8)
        and not fits("128", 8)
        and fits("-128", 8)
        and not fits("-129", 8)
    )
    var mx = (UInt128(1) << 127) - 1
    assert_true(fits(String(mx), 128) and not fits(String(mx + 1), 128))
    assert_true(
        fits(String("-", mx + 1), 128) and not fits(String("-", mx + 2), 128)
    )
    var big = Nat.pow2(299).to_decimal()
    assert_true(not fits(big, 300) and fits(String("-", big), 300))
    assert_true(fits("-1", 16_777_215) and not fits(repeat("9", 40), 100))


def fits_exactly(v: Integer, width: UInt32) -> Bool:
    """Whether the integer fits, by converting it in full."""
    var room = UInt64(width) - 1
    var magnitude = Nat.from_decimal(v.magnitude_digits())
    var bits = magnitude.bit_len()
    return bits <= room or (
        v.is_negative() and bits == room + 1 and magnitude.is_power_of_two()
    )


def test_the_digit_count_bounds_agree_with_the_exact_check() raises:
    for width in range(1, 701):
        var room = UInt64(width) - 1
        var edge = Nat.pow2(room)
        var values: List[String] = [
            edge.to_decimal(),
            Nat.ones(room).to_decimal(),
        ]
        var digits = edge.to_decimal().byte_length()
        for length in range(max(digits - 2, 1), digits + 3):
            values.append(repeat("9", length))
            values.append(String("1", repeat("0", length - 1)))
        for magnitude in values:
            for negative in [False, True]:
                var v = Integer.from_nat(negative, Nat.from_decimal(magnitude))
                assert_equal(
                    v.fits_signed(UInt32(width)),
                    fits_exactly(v, UInt32(width)),
                    String(v, " at ", width),
                )


def test_a_constant_of_millions_of_digits_is_decided_without_converting_it() raises:
    var start = perf_counter_ns()
    var nines = Integer.parse(repeat("9", 5_000_000)).value().copy()
    assert_true(nines.fits_signed(16_777_215))
    var big = Integer.parse(String("1", repeat("0", 5_050_600))).value().copy()
    assert_false(big.fits_signed(16_777_215))
    var secs = (perf_counter_ns() - start) // 1_000_000_000
    assert_true(secs < 20, String("took ", secs, " s"))


def random_digits(mut rng: Rng, length: Int) -> String:
    var s = String()
    for i in range(length):
        var d = rng.below(10)
        if i == 0 and d == 0:
            d = 1 + rng.below(9)
        s += String(d)
    return s^


def near_the_edge(mut rng: Rng, room: UInt64) -> List[String]:
    """Magnitudes near 2^room: itself, 2^room - 1, its digits with a random
    suffix or one digit changed, and random digits of about its length."""
    var edge = Nat.pow2(room).to_decimal()
    var length = edge.byte_length()
    var out: List[String] = [edge, Nat.ones(room).to_decimal()]
    var bytes = edge.as_bytes()
    for _ in range(3):
        var keep = Int(rng.below(UInt64(length)))
        out.append(String(edge[byte=:keep], random_digits(rng, length - keep)))
        var at = Int(rng.below(UInt64(length)))
        var changed = List[Byte](bytes)
        if changed[at] == Byte(57) or (
            changed[at] != Byte(48) and rng.one_in(2)
        ):
            changed[at] -= 1
        else:
            changed[at] += 1
        var first = 0
        while first < len(changed) and changed[first] == Byte(48):
            first += 1
        out.append(String(from_utf8_lossy=Span(changed)[first:]))
    for l in [length - 1, length, length + 1]:
        out.append(random_digits(rng, max(l, 1)))
    var kept = List[String]()
    for s in out:
        if s.byte_length() > 0:
            kept.append(s)
    return kept^


def test_the_check_agrees_with_the_exact_one_on_random_widths_and_values() raises:
    var rng = Rng(37)
    var widths = List[UInt64]()
    for _ in range(300):
        widths.append(1 + rng.below(2_000))
    for _ in range(15):
        widths.append(2_000 + rng.below(18_000))
    var in_band = 0
    for width in widths:
        var room = width - 1
        for magnitude in near_the_edge(rng, room):
            if not below_pow2_by_length(magnitude.byte_length(), room):
                in_band += 1
            for negative in [False, True]:
                var v = Integer.from_nat(negative, Nat.from_decimal(magnitude))
                assert_equal(
                    v.fits_signed(UInt32(width)),
                    fits_exactly(v, UInt32(width)),
                    String(v, " at ", width),
                )
    assert_true(
        in_band > 2_000, String("only ", in_band, " values in the band")
    )


def pow_mod(var base: UInt64, var exp: UInt64, m: UInt64) -> UInt64:
    var acc: UInt64 = 1
    while exp > 0:
        if exp & 1 == 1:
            acc = acc * base % m
        base = base * base % m
        exp >>= 1
    return acc


def test_constants_at_the_largest_width_s_limit_are_decided_in_n_log_n_time() raises:
    var room: UInt64 = 16_777_214
    var edge = pow2_digits(room)
    # Checks of 2^room that do not rely on how it was computed.
    assert_equal(edge.byte_length(), 5_050_445)
    assert_true(edge.startswith("454646324642434501973192831943"))
    assert_true(edge.endswith("999950178145993391164971024384"))
    for m in [UInt64(1_000_000_007), UInt64(998_244_353)]:
        var rem: UInt64 = 0
        for d in edge.as_bytes():
            rem = (rem * 10 + UInt64(d - 48)) % m
        assert_equal(rem, pow_mod(2, room, m), String("2^", room, " mod ", m))
    assert_false(Bool(below_pow2_by_length(edge.byte_length(), room)))
    var head = String(edge[byte = : edge.byte_length() - 1])
    var cases = [
        (String(head, "3"), True),
        (edge, False),
        (String("-", edge), True),
        (String("-", head, "5"), False),
    ]
    for c in cases:
        var v = Integer.parse(c[0]).value().copy()
        var start = perf_counter_ns()
        assert_equal(v.fits_signed(16_777_215), c[1])
        var secs = (perf_counter_ns() - start) // 1_000_000_000
        assert_true(secs < 20, String("took ", secs, " s"))


def test_powers_of_two_agree_with_the_schoolbook_conversion() raises:
    var rng = Rng(10)
    var ks = List[UInt64]()
    for k in range(301):
        ks.append(UInt64(k))
    for _ in range(40):
        ks.append(rng.below(40_000))
    for k in ks:
        assert_equal(pow2_digits(k), Nat.pow2(k).to_decimal(), String("2^", k))


def test_digit_strings_compare_with_powers_of_two() raises:
    assert_equal(cmp_pow2("0", 0), -1)
    assert_equal(cmp_pow2("1", 0), 0)
    assert_equal(cmp_pow2("2", 0), 1)
    assert_equal(cmp_pow2("0", 70), -1)
    var edge = UInt128(1) << 100
    var cases = [
        (edge - 1, -1),
        (edge, 0),
        (edge + 1, 1),
        (edge // 10, -1),
        (edge * 10, 1),
    ]
    for c in cases:
        assert_equal(cmp_pow2(String(c[0]), 100), c[1], String(c[0]))


def test_the_generator_gives_roots_of_every_order_up_to_2_pow_32() raises:
    assert_equal(pow(GENERATOR, (P - 1) // 2), P - 1)
    var w = pow(GENERATOR, (P - 1) >> 32)
    assert_equal(pow(w, UInt64(1) << 31), P - 1)
    assert_equal(pow(w, UInt64(1) << 32), 1)


def test_field_operations_agree_with_u128_arithmetic() raises:
    var p = UInt128(P)
    var rng = Rng(37)
    var values: List[UInt64] = [
        0,
        1,
        2,
        EPS,
        EPS + 1,
        P // 2,
        P - 2,
        P - 1,
        UInt64(1) << 63,
    ]
    for _ in range(200):
        values.append(rng.next_u64() % P)
    for a in values:
        for b in values:
            var wa = UInt128(a)
            var wb = UInt128(b)
            assert_equal(UInt128(add(a, b)), (wa + wb) % p)
            assert_equal(UInt128(sub(a, b)), (wa + p - wb) % p)
            assert_equal(UInt128(mul(a, b)), wa * wb % p)
    for _ in range(10_000):
        var x = (UInt128(rng.next_u64()) << 64) | UInt128(rng.next_u64())
        assert_equal(UInt128(reduce(x)), x % p, String(x))
    assert_equal(reduce(UInt128.max), UInt64(UInt128.max % p))


def test_squares_agree_with_the_schoolbook_product() raises:
    var rng = Rng(5)
    var lens = List[Int]()
    for l in range(70):
        lens.append(l)
    for _ in range(30):
        lens.append(70 + Int(rng.below(500)))
    var bounds: List[UInt64] = [2, 100_000, UInt64(1) << 24]
    for length in lens:
        var bound = bounds[Int(rng.below(3))]
        var a = List[UInt64]()
        for _ in range(length):
            a.append(rng.below(bound))
        var expected = List[UInt64](length=max(2 * length - 1, 0), fill=0)
        for i in range(length):
            for j in range(length):
                expected[i + j] += a[i] * a[j]
        assert_true(square(a) == expected, String("length ", length))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
