"""Division at `i128` (pmatos/funk#22): `sdiv` and `udiv`, each with and without
`exact`, `srem` and `urem`, run natively through the runtime helper
(`docs/decisions/x86-64-backend-lowering.md#division-at-i128`) and checked
against Rust's `i128` and `u128` arithmetic: the port of funk's
`crates/funk/tests/i128_div.rs`. The values cross `2^63` and `2^64`, take
both signs, and take each path of the helper: a divisor below `2^64`, with
a dividend whose high half is below it or not, and a divisor of `2^64` or
more, near its multiples. A run whose source is UB, a zero divisor or
`sdiv` and `srem` of the signed minimum by `-1`, is not made: natively it
may trap. Where a broken `exact` gives poison, a run asks only for a value
of the type (ADR-2026-10-30-2248).
"""

from std.testing import TestSuite, assert_true

from monk_common import build, check_i128, func, module
from monk_common_b import (
    checked_div,
    checked_rem,
    signed,
    uchecked_mul,
    unsigned,
)


def ops() -> List[Tuple[String, String]]:
    """The functions of the module: each op's name and its text. What each
    computes is `computes`; `exact` and the run's UB are left to
    `result`."""
    return [
        (String("sdiv"), String("sdiv")),
        (String("sdiv_exact"), String("sdiv exact")),
        (String("udiv"), String("udiv")),
        (String("udiv_exact"), String("udiv exact")),
        (String("srem"), String("srem")),
        (String("urem"), String("urem")),
    ]


def computes(name: String, a: Int128, b: Int128) raises -> Optional[Int128]:
    """What the function `name` computes, or nothing where the source is UB
    or poison."""
    if name == "sdiv" or name == "sdiv_exact":
        return checked_div(a, b)
    if name == "srem":
        return checked_rem(a, b)
    if b == 0:
        return None
    if name == "udiv" or name == "udiv_exact":
        return signed(unsigned(a) // unsigned(b))
    if name == "urem":
        return signed(unsigned(a) % unsigned(b))
    raise Error("no op ", name)


def ub(name: String, a: Int128, b: Int128) -> Bool:
    """Whether the source is UB on `a` and `b`: a zero divisor, or `sdiv`
    and `srem` of the signed minimum by `-1`."""
    return b == 0 or (
        name.startswith("s") and a == Int128(1) << 127 and b == -1
    )


def result(name: String, a: Int128, b: Int128) raises -> Optional[Int128]:
    """What `name` gives on `a` and `b`, which are not UB: the exact
    result, or nothing where `exact` is broken, so that the result is
    poison."""
    guard case .Some(q) = computes(name, a, b) else:
        raise Error("not UB")
    var exact = True
    if name == "sdiv_exact":
        exact = checked_rem(a, b) == Optional[Int128](Int128(0))
    elif name == "udiv_exact":
        exact = unsigned(a) % unsigned(b) == 0
    if exact:
        return q
    return None


def executable(name: String) raises -> String:
    """The executable of the six functions."""
    var funcs = List[String]()
    for op in ops():
        var line = String("%r: i128 = ", op[1], " %a, %b")
        funcs.append(
            func(op[0], "%a: i128, %b: i128", "i128", [line, "ret %r"])
        )
    return build(name, module(funcs))


def run_pairs(exe: String, pairs: List[Tuple[Int128, Int128]]) raises -> Int:
    """Runs each op on each pair of `pairs` that is not UB, and returns how
    many runs gave poison."""
    var poison = 0
    for p in pairs:
        var a = p[0]
        var b = p[1]
        var sa = String(a)
        var sb = String(b)
        for op in ops():
            var name = op[0]
            if ub(name, a, b):
                continue
            var r = result(name, a, b)
            if not r:
                poison += 1
            check_i128(exe, [String("@", name), sa, sb], r)
    return poison


comptime VALUES: List[Int128] = [
    0,
    1,
    -1,
    2,
    7,
    -7,
    Int128(1) << 127,
    (Int128(1) << 127) + 1,
    ~(Int128(1) << 127),
    (Int128(1) << 63) - 1,
    Int128(1) << 63,
    -(Int128(1) << 63),
    (Int128(1) << 64) - 1,
    Int128(1) << 64,
    (Int128(1) << 64) + 1,
    -(Int128(1) << 64),
    -(Int128(1) << 64) - 1,
    Int128(3) << 64,
    (Int128(1) << 100) + 12345,
    -(Int128(1) << 100) - 12345,
    0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210,
    -0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210,
]
"""The boundary bit patterns, values on either side of `2^63`, `2^64` and
`2^127` and their negations, small divisors of both signs, and values
whose halves differ."""


def all_pairs(values: List[Int128]) -> List[Tuple[Int128, Int128]]:
    var pairs = List[Tuple[Int128, Int128]]()
    for a in values:
        for b in values:
            pairs.append((a, b))
    return pairs^


def test_every_pair_of_values_divides_as_rust_does() raises:
    var exe = executable("i128-div-values")
    var poison = run_pairs(exe, all_pairs(materialize[VALUES]()))
    assert_true(poison > 0, "no division leaves a remainder under exact")


def test_divisors_below_2_to_the_64_divide_by_one_digit() raises:
    """A divisor below `2^64` takes two `divq`; the first leaves a remainder
    of the dividend's high half, zero or not, that the second divides with
    the low half. A dividend whose high half is below the divisor gives a
    quotient whose high half is 0, and one at or above it a quotient wider
    than 64 bits."""
    var exe = executable("i128-div-narrow")
    var divisors: List[Int128] = [
        1,
        3,
        10,
        0xFFFF_FFFF,
        (Int128(1) << 63) - 25,
        Int128(1) << 63,
        (Int128(1) << 64) - 59,
        (Int128(1) << 64) - 1,
    ]
    var pairs = List[Tuple[Int128, Int128]]()
    for b in divisors:
        var dividends: List[Int128] = [
            b - 1,
            b,
            b + 1,
            (b << 32) + 17,
            (b << 63) | 5,
            b * b,
            b * b - 1,
            ((b - 1) << 64) | ((Int128(1) << 64) - 1),
            ((Int128(1) << 64) - 1) << 64,
            ~(Int128(1) << 127),
            Int128(1) << 127,
            -1,
        ]
        for a in dividends:
            pairs.append((a, b))
            pairs.append((a, -b))
    _ = run_pairs(exe, pairs)


def test_divisors_of_2_to_the_64_or_more_divide_bit_by_bit() raises:
    """A divisor of `2^64` or more takes the restoring division, whose
    quotient fits in 64 bits: dividends near its multiples set each bit of
    the quotient or leave it clear, and a divisor of `2^127` or more, read
    as unsigned, gives a quotient of 0 or 1."""
    var exe = executable("i128-div-wide")
    var divisors: List[Int128] = [
        Int128(1) << 64,
        (Int128(1) << 64) + 1,
        (Int128(5) << 64) + 3,
        0x0000_0001_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF,
        (Int128(1) << 126) + (Int128(1) << 70) + 99,
        ~(Int128(1) << 127),
        (Int128(1) << 127) + 1,
        -(Int128(1) << 64) - 7,
    ]
    var pairs = List[Tuple[Int128, Int128]]()
    for b in divisors:
        var u = unsigned(b)
        var near: List[UInt128] = [u - 1, u, u + 1, u * 2]
        var ks: List[UInt128] = [
            2,
            3,
            0xFFFF,
            UInt128(1) << 40,
            (UInt128(1) << 63) + 1,
        ]
        for k in ks:
            if case .Some(m) = uchecked_mul(u, k):
                near.extend([m - 1, m, m + 1, m + (u - 1)])
        near.extend(
            [
                UInt128.max,
                UInt128.max - 1,
                UInt128(1) << 127,
                (UInt128(1) << 127) - 1,
                0,
                1,
            ]
        )
        for a in near:
            pairs.append((signed(a), b))
            pairs.append((signed(a), 0 - b))
    _ = run_pairs(exe, pairs)


@fieldwise_init
struct XorShift(Copyable, Movable):
    """The fixed sequence of xorshift values that the random pairs come
    from."""

    var state: UInt64

    def next(mut self) -> UInt64:
        self.state ^= self.state << 13
        self.state ^= self.state >> 7
        self.state ^= self.state << 17
        return self.state

    def value(mut self) -> Int128:
        """A value cut to a random number of bits and given a random
        sign."""
        var high = UInt128(self.next()) << 64
        var v = high | UInt128(self.next())
        var bits = self.next() % 128 + 1
        var x = signed(v >> UInt128(128 - bits))
        if self.next() % 2 == 0:
            return x
        return 0 - x


def test_pseudo_random_pairs_divide_as_rust_does() raises:
    """Pairs from a fixed sequence of xorshift values, each cut to a random
    number of bits and given a random sign."""
    var exe = executable("i128-div-random")
    var rng = XorShift(0x2545_F491_4F6C_DD1D)
    var pairs = List[Tuple[Int128, Int128]]()
    for _ in range(300):
        var a = rng.value()
        var b = rng.value()
        pairs.append((a, b))
    _ = run_pairs(exe, pairs)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
