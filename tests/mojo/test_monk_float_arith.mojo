"""The float arithmetic runs natively at `f32` and `f64` (pmatos/funk#229, pmatos/funk#310,
`docs/decisions/x86-64-backend-lowering-floats.md#float-arithmetic`): the
port of funk's `crates/funk/tests/float_arith.rs`. `fadd`, `fsub`,
`fmul`, `fdiv`, `frem`, `fmod`, `sqrt`, `fneg`, `fabs` and `fma`. Each
result is checked against the host's own IEEE 754 arithmetic, on the hard
values (zeros of both signs, subnormals, ones, the largest finite values,
infinities and NaNs) and, for `fma`, `frem` and `fmod`, whose lowerings
call routines of their own, on many random operands as well: for `fma`,
products that cancel against the addend, results far below the smallest
normal number, and results that overflow; for `frem` and `fmod`, operands
far apart and quotients halfway between two integers. The host's `fmod` is
C's (`c_fmod`), and `remainder` builds IEEE 754's remainder from it
exactly. A NaN result may be any NaN (ADR-2026-11-09-1549), so where the
host gives a NaN the test asks only for a NaN.

Each batch is one function that applies its op to constants and returns
every result, so one build and one run check many cases.
"""

from std.math import fma, isfinite, isinf, sqrt
from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.float_arith import float_arith_table
from monk_ir.dialects.core.float_text import spell_float

from monk_common import build, float_bits, func, module, run
from monk_common_b import bits32, bits64, c_fmod, f32_of, f64_of, hex_list


@fieldwise_init
struct Format(ImplicitlyCopyable):
    """A float format the backend lowers, with the host's arithmetic on
    it."""

    var name: StaticString
    var e: UInt64
    var m: UInt64

    def width(self) -> UInt64:
        return 1 + self.e + self.m

    def mask(self) -> UInt64:
        """The bits of a value of the format: its low `width` bits."""
        return UInt64.max >> (64 - self.width())

    def is_nan(self, b: UInt64) -> Bool:
        var exp = (b >> self.m) & ((UInt64(1) << self.e) - 1)
        var frac = b & ((UInt64(1) << self.m) - 1)
        return exp == (UInt64(1) << self.e) - 1 and frac != 0

    def host(self, op: String, x: List[UInt64]) -> UInt64:
        """The host's result of `op` on the bits `x`."""
        if self.width() == 32:
            var f = List[Float32]()
            for b in x:
                f.append(f32_of(b))
            var r: Float32
            if op == "fadd":
                r = f[0] + f[1]
            elif op == "fsub":
                r = f[0] - f[1]
            elif op == "fmul":
                r = f[0] * f[1]
            elif op == "fdiv":
                r = f[0] / f[1]
            elif op == "frem":
                r = Float32(remainder(Float64(f[0]), Float64(f[1])))
            elif op == "fmod":
                r = Float32(c_fmod(Float64(f[0]), Float64(f[1])))
            elif op == "sqrt":
                r = sqrt(f[0])
            elif op == "fneg":
                r = -f[0]
            elif op == "fabs":
                r = abs(f[0])
            else:
                r = fma(f[0], f[1], f[2])
            return bits32(r)
        var f = List[Float64]()
        for b in x:
            f.append(f64_of(b))
        var r: Float64
        if op == "fadd":
            r = f[0] + f[1]
        elif op == "fsub":
            r = f[0] - f[1]
        elif op == "fmul":
            r = f[0] * f[1]
        elif op == "fdiv":
            r = f[0] / f[1]
        elif op == "frem":
            r = remainder(f[0], f[1])
        elif op == "fmod":
            r = c_fmod(f[0], f[1])
        elif op == "sqrt":
            r = sqrt(f[0])
        elif op == "fneg":
            r = -f[0]
        elif op == "fabs":
            r = abs(f[0])
        else:
            r = fma(f[0], f[1], f[2])
        return bits64(r)


comptime F32 = Format("f32", 8, 23)
comptime F64 = Format("f64", 11, 52)


def remainder(x: Float64, y: Float64) -> Float64:
    """IEEE 754's remainder of `x` and `y`: `x - n * y`, with `n` the
    quotient `x / y` rounded to nearest, ties to even, built exactly from
    C's `fmod`, which is Rust's `%`. `r = x % y` has `x`'s sign and
    `|r| < |y|`; the remainder is `r`, or `r` moved by `|y|` toward
    zero's other side when `|r|` passes `|y| / 2`, or reaches it with an
    odd truncated quotient. That quotient is odd when `|x| % 2|y|` reaches
    `|y|`, or, when `2|y|` overflows and the quotient is below 2, when
    `|x|` reaches `|y|`. `2|r|` is exact, or infinite and so past `|y|`,
    and `|r| - |y|` is exact, since `|r|` lies between `|y| / 2` and `|y|`
    there (Sterbenz). An `f32`'s remainder computed at `f64` is exact, and
    `f32` holds it."""
    var r = c_fmod(x, y)
    if not isfinite(r) or isinf(y) or r == 0.0:
        return r
    var ar = abs(r)
    var ay = abs(y)
    var twice = 2.0 * ay
    var odd: Bool
    if isfinite(twice):
        odd = c_fmod(abs(x), twice) >= ay
    else:
        odd = abs(x) >= ay
    var v = ar
    if 2.0 * ar > ay or (2.0 * ar == ay and odd):
        v = ar - ay
    if bits64(x) >> 63 == 1:
        return -v
    return v


def hard(f: Format) -> List[UInt64]:
    """The hard bit patterns of `f`."""
    if f.width() == 32:
        return [
            0,
            0x8000_0000,
            1,
            0x8000_0001,
            0x007F_FFFF,
            0x0080_0000,
            0x3F80_0000,
            0xBF80_0000,
            0x3F80_0001,
            0x4040_0000,
            0x7F7F_FFFF,
            0x7F80_0000,
            0xFF80_0000,
            0x7FC0_0000,
            0xFFC0_0001,
            0x7F80_0001,
        ]
    return [
        0,
        0x8000_0000_0000_0000,
        1,
        0x8000_0000_0000_0001,
        0x000F_FFFF_FFFF_FFFF,
        0x0010_0000_0000_0000,
        0x3FF0_0000_0000_0000,
        0xBFF0_0000_0000_0000,
        0x3FF0_0000_0000_0001,
        0x4008_0000_0000_0000,
        0x7FEF_FFFF_FFFF_FFFF,
        0x7FF0_0000_0000_0000,
        0xFFF0_0000_0000_0000,
        0x7FF8_0000_0000_0000,
        0xFFF0_0000_0000_0001,
        0x7FF4_0000_0000_0000,
    ]


def op_text(op: String) -> String:
    """The text of op `op`, with its attribute when it rounds."""
    for entry in float_arith_table():
        if entry[0] == op and entry[2]:
            return String(op, " round(rne)")
    return op


def native(
    name: String, f: Format, op: String, cases: List[List[UInt64]]
) raises -> List[UInt64]:
    """Runs `op` on each case of `cases` at `f` natively, and returns the
    bits of each result."""
    var t = String(f.name)
    var body = List[String]()
    var results = List[String]()
    var types = List[String]()
    for i in range(len(cases)):
        var operands = List[String]()
        for j in range(len(cases[i])):
            var lit = spell_float(
                UInt32(f.e), UInt32(f.m), UInt128(cases[i][j])
            )
            body.append(String("%c", i, "_", j, ": ", t, " = const ", lit))
            operands.append(String("%c", i, "_", j))
        var ops = String(", ").join(operands)
        body.append(String("%r", i, ": ", t, " = ", op_text(op), " ", ops))
        results.append(String("%r", i))
        types.append(t)
    body.append(String("ret ", String(", ").join(results)))
    var batch = func("batch", "", String(", ").join(types), body)
    var exe = build(name, module([batch]))
    var ran = run(exe, ["@batch"])
    assert_equal(ran.status, 0, String(ran.stdout, ran.stderr))
    return float_bits(ran.stdout, f.mask())


def check(
    name: String, f: Format, op: String, cases: List[List[UInt64]]
) raises:
    """Checks `op` on every case at `f`, in batches of 64, against the
    host."""
    for start in range(0, len(cases), 64):
        var batch = List[List[UInt64]]()
        for i in range(start, min(start + 64, len(cases))):
            batch.append(cases[i].copy())
        var got = native(String(name, "-", start // 64), f, op, batch)
        for i in range(len(batch)):
            var g = got[i]
            var want = f.host(op, batch[i])
            var ok = f.is_nan(g) if f.is_nan(want) else g == want
            assert_true(
                ok,
                String(
                    op,
                    " at ",
                    f.name,
                    " of ",
                    hex_list(batch[i]),
                    ": ",
                    hex(g),
                    ", not ",
                    hex(want),
                ),
            )


def hard_cases(f: Format, n: Int) -> List[List[UInt64]]:
    """Every case of `n` operands drawn from the hard values of `f`."""
    var cases: List[List[UInt64]] = [List[UInt64]()]
    for _ in range(n):
        var next = List[List[UInt64]]()
        for c in cases:
            for v in hard(f):
                var d = c.copy()
                d.append(v)
                next.append(d^)
        cases = next^
    return cases^


def test_each_op_of_two_operands_runs_on_the_hard_values() raises:
    var formats: List[Format] = [F32, F64]
    for f in formats:
        for op in ["fadd", "fsub", "fmul", "fdiv", "frem", "fmod"]:
            check(String(op, "-", f.name), f, op, hard_cases(f, 2))


def test_each_op_of_one_operand_runs_on_the_hard_values() raises:
    var formats: List[Format] = [F32, F64]
    for f in formats:
        for op in ["sqrt", "fneg", "fabs"]:
            check(String(op, "-", f.name), f, op, hard_cases(f, 1))


def test_fneg_and_fabs_keep_a_nan_s_payload() raises:
    """`fneg` and `fabs` change only the sign bit, a NaN's too."""
    var formats: List[Format] = [F32, F64]
    for f in formats:
        var sign = UInt64(1) << (f.width() - 1)
        var nans = List[List[UInt64]]()
        for b in hard(f):
            if f.is_nan(b):
                nans.append([b])
        var neg = native(String("fneg-nan-", f.name), f, "fneg", nans)
        var abs = native(String("fabs-nan-", f.name), f, "fabs", nans)
        for i in range(len(nans)):
            var x = nans[i][0]
            assert_equal(neg[i], x ^ sign, hex(x))
            assert_equal(abs[i], x & ~sign, hex(x))


def test_fma_runs_on_the_hard_values() raises:
    var formats: List[Format] = [F32, F64]
    for f in formats:
        check(String("fma-", f.name), f, "fma", hard_cases(f, 3))


@fieldwise_init
struct Rng(Copyable, Movable):
    """A xorshift generator, so that each run draws the same operands."""

    var state: UInt64

    def next(mut self) -> UInt64:
        self.state ^= self.state << 13
        self.state ^= self.state >> 7
        self.state ^= self.state << 17
        return self.state

    def float(mut self, f: Format, lo: UInt64, hi: UInt64) -> UInt64:
        """A float of `f` whose exponent field lies in `lo..hi`."""
        var mantissa = self.next() & ((UInt64(1) << f.m) - 1)
        var exponent = lo + self.next() % (hi - lo)
        var sign = self.next() & 1
        return (sign << (f.width() - 1)) | (exponent << f.m) | mantissa


def random_fma(f: Format, mut rng: Rng) -> List[List[UInt64]]:
    """Random operands of `fma` at `f`: any bits; a product and the
    negation of its rounded value, nudged, so that they cancel; products and
    addends near and below the smallest normal number; and near the
    largest."""
    var top = (UInt64(1) << f.e) - 1
    var bias = top // 2
    var cases = List[List[UInt64]]()
    for _ in range(128):
        var c = List[UInt64]()
        for _ in range(3):
            c.append(rng.next() & f.mask())
        cases.append(c^)
    for _ in range(256):
        var a = rng.float(f, bias - 20, bias + 20)
        var b = rng.float(f, bias - 20, bias + 20)
        var p = f.host("fmul", [a, b]) ^ (UInt64(1) << (f.width() - 1))
        var nudge = rng.next() % 3
        var c = p
        if nudge == 1:
            c = p + 1
        elif nudge == 2:
            c = p - 1
        cases.append([a, b, c])
    for _ in range(256):
        var a = rng.float(f, 0, bias // 2)
        var b = rng.float(f, bias // 2, bias + 4)
        var c = rng.float(f, 0, 3)
        cases.append([a, b, c])
    for _ in range(128):
        var a = rng.float(f, top - bias // 2, top)
        var b = rng.float(f, bias, bias + bias // 2)
        var c = rng.float(f, top - 4, top)
        cases.append([a, b, c])
    return cases^


def f32_double_rounding() -> List[List[UInt64]]:
    """Operands of `fma` at `f32` whose exact result lies above a tie of
    `f32` by less than an ulp of `f64`: `a * b` is half an ulp of `c` and
    a tail that `f64` cannot hold. Rounding the sum to `f64` first, to
    nearest or toward zero, lands on the tie, which then goes to the even
    neighbour, below the exact result. With `a = (1 + i * 2^-23) * 2^-24`
    and `b = 1 - (2i - 1) * 2^-24`, `a * b` is `2^-24` and a little more.
    """
    var cases = List[List[UInt64]]()
    for i in range(UInt64(1984), UInt64(2049)):
        var a = 0x3380_0000 | i
        var n = Float32((UInt64(1) << 24) - (2 * i - 1))
        var b = bits32(n / Float32(UInt64(1) << 24))
        for c in [UInt64(0x3F80_0000), UInt64(0x3F80_0002)]:
            cases.append([a, b, c])
            cases.append([a | 0x8000_0000, b, c | 0x8000_0000])
    return cases^


def rounds_twice(operands: List[UInt64]) -> UInt64:
    """`fma` at `f32` of `operands`, rounded to `f64` before `f32`."""
    var x = List[Float64]()
    for b in operands:
        x.append(Float64(f32_of(b)))
    return bits32(Float32(x[0] * x[1] + x[2]))


def test_fma_at_f32_rounds_once_where_a_double_rounding_would_tie() raises:
    var cases = f32_double_rounding()
    var differs = False
    for c in cases:
        differs = differs or rounds_twice(c) != F32.host("fma", c)
    assert_true(differs)
    check("fma-double-rounding", F32, "fma", cases)


def test_fma_rounds_once_on_random_operands() raises:
    var rng = Rng(0x9E37_79B9_7F4A_7C15)
    var formats: List[Format] = [F32, F64]
    for f in formats:
        var cases = random_fma(f, rng)
        check(String("fma-random-", f.name), f, "fma", cases)


def test_the_remainder_s_examples_and_ties() raises:
    """The examples of pmatos/funk#310: `5.5 frem 2 = -0.5` and `5.5 fmod 2 = 1.5`, and
    quotients halfway between two integers, which go to the even one."""
    assert_equal(remainder(5.5, 2.0), -0.5)
    assert_equal(remainder(3.0, 2.0), -1.0)
    assert_equal(remainder(5.0, 2.0), 1.0)
    assert_equal(bits64(remainder(-4.0, 2.0)), bits64(-0.0))
    var pairs: List[Tuple[Float64, Float64]] = [
        (5.5, 2.0),
        (3.0, 2.0),
        (5.0, 2.0),
        (-5.5, 2.0),
        (-4.0, 2.0),
    ]
    var cases = List[List[UInt64]]()
    for p in pairs:
        cases.append([bits64(p[0]), bits64(p[1])])
    for op in ["frem", "fmod"]:
        var got = native(String(op, "-examples"), F64, op, cases)
        var want = List[UInt64]()
        for c in cases:
            want.append(F64.host(op, c))
        assert_true(got == want, op)


def random_rem(f: Format, mut rng: Rng) -> List[List[UInt64]]:
    """Random operands of `frem` and `fmod` at `f`: any bits; operands
    whose exponents lie far apart, which the routine reduces in many steps;
    and `x = (2k + 1) * y / 2`, whose quotient is halfway between two
    integers."""
    var top = (UInt64(1) << f.e) - 1
    var cases = List[List[UInt64]]()
    for _ in range(128):
        var c = List[UInt64]()
        for _ in range(2):
            c.append(rng.next() & f.mask())
        cases.append(c^)
    for _ in range(256):
        var x = rng.float(f, top - top // 4, top)
        var y = rng.float(f, 0, top // 4)
        cases.append([x, y])
    for _ in range(128):
        var y = rng.float(f, top // 4, top // 2) & ~UInt64(0xFF)
        var k = rng.next() % 64
        var x: UInt64
        if f.width() == 32:
            x = bits32(Float32(2 * k + 1) * f32_of(y) * 0.5)
        else:
            x = bits64(Float64(2 * k + 1) * f64_of(y) * 0.5)
        cases.append([x, y])
    return cases^


def test_frem_and_fmod_are_exact_on_random_operands() raises:
    var rng = Rng(0x2545_F491_4F6C_DD1D)
    var formats: List[Format] = [F32, F64]
    for f in formats:
        var cases = random_rem(f, rng)
        for op in ["frem", "fmod"]:
            check(String(op, "-random-", f.name), f, op, cases)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
