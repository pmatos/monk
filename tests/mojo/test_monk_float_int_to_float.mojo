"""`sitofp` and `uitofp` run natively from `i1`, `i8`, `i16`, `i32`, `i64`
and `i128` to `f32` and `f64` (pmatos/funk#241,
`docs/decisions/x86-64-backend-lowering-floats.md#conversions-from-integers`):
the port of funk's `crates/funk/tests/float_int_to_float.rs`. Each result
is checked against the host's own conversion, Rust's `as` and Mojo's
casts, which round to nearest, ties to even, and give an infinity past the
largest finite value, as `round(rne)` asks.

The cases are the boundary values of each width, the powers of two and
their neighbours, the integers halfway between two floats of each format,
just above and below them, and random values. An operand narrower than 64
bits is the `trunc` of an `i64` whose high bits are random, so the
conversion must read only the operand's own bits.

Each batch is one function that converts constants and returns every
result, so one build and one run check many cases.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_common import Bits, build, float_bits, module, returning, run_func
from monk_common_b import as_i64, bits32, bits64, signed

comptime WIDTHS: List[UInt32] = [1, 8, 16, 32, 64, 128]
"""The widths the backend lowers."""


@fieldwise_init
struct Format(ImplicitlyCopyable):
    """A float format the backend lowers: its name, its width and its
    precision, the bits of its mantissa with the hidden one."""

    var name: StaticString
    var bits: UInt32
    var precision: UInt32


comptime F32 = Format("f32", 32, 24)
comptime F64 = Format("f64", 64, 53)


def host(f: Format, w: UInt32, v: UInt128, is_signed: Bool) -> UInt64:
    """The host's conversion of the bits `v` of `iW` to `f`, read as signed
    when `is_signed`."""
    var s = UInt128(128 - w)
    var x = signed(v << s) >> signed(s)
    var u = (v << s) >> s
    if f.bits == 32:
        if is_signed:
            return bits32(x.cast[DType.float32]())
        return bits32(u.cast[DType.float32]())
    if is_signed:
        return bits64(x.cast[DType.float64]())
    return bits64(u.cast[DType.float64]())


def cases(w: UInt32, mut bits: Bits) -> List[UInt128]:
    """The cases of `iW`, as bits: the boundary values, each power of two
    that matters to `f32` or `f64` with its neighbours, the integers
    halfway between two floats of either format near it and next to them,
    and random values."""
    var mask = UInt128.max >> UInt128(128 - w)
    var top = mask >> 1
    var vs: List[UInt128] = [0, 1, mask, top, top + 1, top - 1]
    var ks: List[UInt32] = [
        1,
        7,
        15,
        23,
        24,
        25,
        31,
        52,
        53,
        54,
        62,
        63,
        64,
        100,
        126,
        127,
    ]
    for k in ks:
        if k >= w:
            continue
        var p = UInt128(1) << UInt128(k)
        vs.extend([p, p - 1, p + 1, (p << 1) - 1])
        for precision in [F32.precision, F64.precision]:
            if k >= precision:
                # Halfway between 2^k and the next float, and just above.
                var half = UInt128(1) << UInt128(k - precision)
                vs.extend([p + half, p + half + 1, p + 3 * half, p + half - 1])
    # Each value negated too, so that `sitofp` meets negative ties and a
    # negative `i128` whose magnitude fits in 64 bits.
    for v in vs.copy():
        vs.append(0 - v)
    for _ in range(16):
        vs.append(bits.wide())
    var masked = List[UInt128]()
    for v in vs:
        masked.append(v & mask)
    sort(masked)
    var unique = List[UInt128]()
    for v in masked:
        if len(unique) == 0 or unique[len(unique) - 1] != v:
            unique.append(v)
    return unique^


def operand(
    name: String, w: UInt32, v: UInt128, high: UInt64, mut body: List[String]
):
    """The text of an operand of `iW` with the bits `v`: a constant, or
    below 64 bits the `trunc` of an `i64` constant whose bits above `W`
    are `high`'s."""
    var low = (v & UInt128(UInt64.max)).cast[DType.uint64]()
    if w == 128:
        body.append(String("%", name, ": i128 = const ", signed(v)))
    elif w == 64:
        body.append(String("%", name, ": i64 = const ", as_i64(low)))
    else:
        var wide = (high << UInt64(w)) | low
        body.append(String("%", name, "h: i64 = const ", as_i64(wide)))
        body.append(String("%", name, ": i", w, " = trunc %", name, "h"))


@fieldwise_init
struct Batch(Copyable, Movable):
    """The cases of one function: its name, their width and their bits."""

    var name: String
    var w: UInt32
    var vs: List[UInt128]


def check(f: Format, op: String) raises:
    """Converts each case of `iW` to `f` with `op` natively, in batches of
    64, and checks each result against the host."""
    var is_signed = op == "sitofp"
    var bits = Bits(0x2401)
    var funcs = List[String]()
    var batches = List[Batch]()
    for w in materialize[WIDTHS]():
        var cs = cases(w, bits)
        for start in range(0, len(cs), 64):
            var batch = List[UInt128]()
            for i in range(start, min(start + 64, len(cs))):
                batch.append(cs[i])
            var body = List[String]()
            for i in range(len(batch)):
                operand(String("c", i), w, batch[i], bits.next(), body)
                body.append(
                    String(
                        "%r", i, ": ", f.name, " = ", op, " round(rne) %c", i
                    )
                )
            var name = String("i", w, "_", start // 64)
            funcs.append(returning(name, body^, String(f.name), len(batch)))
            batches.append(Batch(name, w, batch^))
    var exe = build(String(op, "-", f.name), module(funcs))
    for b in batches:
        var stdout = run_func(exe, b.name)
        var got = float_bits(stdout, UInt64.max >> UInt64(64 - f.bits))
        assert_equal(len(got), len(b.vs), stdout)
        for i in range(len(b.vs)):
            var v = b.vs[i]
            var want = host(f, b.w, v, is_signed)
            assert_equal(
                got[i],
                want,
                String(op, " of i", b.w, " ", hex(v), " to ", f.name),
            )


def test_sitofp_to_f32_rounds_as_the_host_does() raises:
    check(F32, "sitofp")


def test_sitofp_to_f64_rounds_as_the_host_does() raises:
    check(F64, "sitofp")


def test_uitofp_to_f32_rounds_as_the_host_does() raises:
    check(F32, "uitofp")


def test_uitofp_to_f64_rounds_as_the_host_does() raises:
    check(F64, "uitofp")


def test_the_cases_reach_every_path_of_the_lowering() raises:
    """The cases include the edges that the lowering takes apart: an
    unsigned `i64` of `2^63` or more, an `i128` with bits only in its low
    half or in both, the signed minimum of `i128`, and `2^128 - 1`, which
    overflows `f32`."""
    var bits = Bits(0x2401)
    var c64 = cases(64, bits)
    var any64 = False
    for v in c64:
        any64 = any64 or (v >> 63 == 1 and v & 1 == 1)
    assert_true(any64)
    var c128 = cases(128, bits)
    var min = UInt128(1) << 127
    assert_true(min in c128 and UInt128.max in c128)
    var low = False
    for v in c128:
        low = low or (v >> 64 == 0 and v >> 63 == 1)
    assert_true(low)
    # A negative i128 whose magnitude is in [2^63, 2^64), and one with bits
    # below the f64 tie at 2^63.
    assert_true(0 - (UInt128(1) << 63) in c128)
    assert_true(0 - ((UInt128(1) << 63) + (1 << 10) + 1) in c128)
    assert_equal(host(F32, 128, UInt128.max, False), 0x7F80_0000)
    assert_equal(host(F32, 128, min, True), 0xFF00_0000)
    assert_equal(host(F64, 1, 1, True), bits64(-1.0))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
