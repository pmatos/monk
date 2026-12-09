"""Checks of the conversions between floats and integers in generated
programs (#47): each program has `@convert.to_int` and `@convert.from_int`,
and the stated results of the first are those of a decoding of its argument's
bits."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.float_text import read_float
from monk_ir.dialects.core.types import float_format, int_width
from monk_ir.generate import convert
from monk_ir.generate.draw import backend_widths
from monk_ir.generate.program import program
from monk_ir.generate.rng import Rng
from monk_ir.text.chars import print_symbol
from generated import funcs, top_ops

comptime SEEDS = 200


def as_int(w: UInt32, negative: Bool, magnitude: UInt128) -> String:
    """`-magnitude` or `magnitude` at `iW`, wrapped, as `koan-ref` prints
    it: signed, and `true` or `false` at `i1`."""
    var mask = UInt128.max if w == 128 else (UInt128(1) << UInt128(w)) - 1
    var bits = (~magnitude + 1 if negative else magnitude) & mask
    if w == 1:
        return "true" if bits == 1 else "false"
    if bits >> UInt128(w - 1) == 1:
        return String("-", ((~bits) & mask) + 1)
    return String(bits)


def truncated(
    e: UInt32, m: UInt32, b: UInt128
) -> Tuple[Bool, UInt128, Bool, Bool]:
    """The sign, the magnitude truncated toward zero, whether the bits `b` of
    `float<e,m>` are finite, and whether the magnitude is `2^128` or more,
    which a `UInt128` does not hold, which the test reads apart from the
    generator."""
    var negative = (b >> UInt128(e + m)) & 1 == 1
    var biased = Int((b >> UInt128(m)) & ((UInt128(1) << UInt128(e)) - 1))
    var mantissa = b & ((UInt128(1) << UInt128(m)) - 1)
    if biased == (1 << Int(e)) - 1:
        return (negative, UInt128(0), False, False)
    if biased == 0:
        return (negative, UInt128(0), True, False)
    var significand = mantissa | (UInt128(1) << UInt128(m))
    var shift = biased - ((1 << Int(e - 1)) - 1) - Int(m)
    if shift >= 0:
        if shift > 127 or (
            shift > 0 and significand >> UInt128(128 - shift) != 0
        ):
            return (negative, UInt128.max, True, True)
        return (negative, significand << UInt128(shift), True, False)
    if -shift > 127:
        return (negative, UInt128(0), True, False)
    return (negative, significand >> UInt128(-shift), True, False)


def has_fraction(e: UInt32, m: UInt32, b: UInt128) -> Bool:
    """Whether the finite bits `b` of `float<e,m>` are not a whole number."""
    var biased = Int((b >> UInt128(m)) & ((UInt128(1) << UInt128(e)) - 1))
    var mantissa = b & ((UInt128(1) << UInt128(m)) - 1)
    if biased == 0:
        return mantissa != 0
    var significand = mantissa | (UInt128(1) << UInt128(m))
    var shift = biased - ((1 << Int(e - 1)) - 1) - Int(m)
    if shift >= 0:
        return False
    if -shift > 127:
        return True
    return significand & ((UInt128(1) << UInt128(-shift)) - 1) != 0


def fits(
    w: UInt32, signed: Bool, negative: Bool, magnitude: UInt128, exceeds: Bool
) -> Bool:
    """Whether `iW`, read as signed or unsigned, holds the integer."""
    if magnitude == 0 and not exceeds:
        return True
    if signed:
        var half = UInt128(1) << UInt128(w - 1)
        if exceeds:
            return False
        return magnitude <= half - 1 or (negative and magnitude == half)
    if negative or exceeds:
        return False
    return w == 128 or magnitude < UInt128(1) << UInt128(w)


def test_stated_results_are_those_of_the_argument_bits() raises:
    var symbol = print_symbol(String(convert.TO_INT))
    var poison = 0
    var values = 0
    var fractions = 0
    var near_i128 = 0
    var edge_below = 0
    var above_128 = 0
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var fs = funcs(p.module)
        var signed: UInt32 = 0
        var unsigned: UInt32 = 0
        var e: UInt32 = 0
        var m: UInt32 = 0
        for f in fs:
            if f.name == convert.TO_INT:
                var fmt = float_format(f.params[0].ty).value()
                e = fmt[0]
                m = fmt[1]
                for op in top_ops(f):
                    if op.name == "fptosi":
                        signed = int_width(op.results[0].ty).value()
                    elif op.name == "fptoui":
                        unsigned = int_width(op.results[0].ty).value()
        assert_true(e != 0, String("seed ", seed, ": no @convert.to_int"))
        var inf = ((UInt128(1) << UInt128(e)) - 1) << UInt128(m)
        var at = convert.at_128(e, m)
        var below_128 = at - 1 if at < inf else inf - 1
        var stated = 0
        for r in p.runs:
            if r.func != symbol or not r.expect:
                continue
            stated += 1
            var b = read_float(e, m, r.args[0]).value()
            var t = truncated(e, m, b)
            if t[2]:
                if t[1] >> 126 != 0:
                    near_i128 += 1
                if t[3]:
                    above_128 += 1
            else:
                above_128 += 1
            if unsigned == 128 and b == below_128:
                edge_below += 1
            var expected = List[String]()
            for k in range(2):
                var w = signed if k == 0 else unsigned
                if t[2] and fits(w, k == 0, t[0], t[1], t[3]):
                    expected.append(as_int(w, t[0], t[1]))
                    values += 1
                else:
                    expected.append("poison")
                    poison += 1
            expected.append(as_int(1 + e + m, False, b))
            match r.expect.value():
                case .values(v):
                    assert_equal(v, expected, String("seed ", seed))
                    if has_fraction(e, m, b):
                        fractions += 1
                case _:
                    raise Error("@convert.to_int must return")
        assert_equal(
            stated,
            3 if unsigned == 128 else 1,
            String("seed ", seed, ": stated runs"),
        )
    assert_true(poison > SEEDS // 4, String(poison, " poison"))
    assert_true(values > SEEDS // 4, String(values, " values"))
    assert_true(fractions > SEEDS // 4, String(fractions, " fractions"))
    assert_true(near_i128 > 0, "no stated number near the ends of i128")
    assert_true(edge_below > 0, "no stated float just below 2^128")
    assert_true(above_128 > 0, "no stated float at or above 2^128")


def test_conversions_reach_every_width_of_the_backend() raises:
    var widths = List[List[UInt32]]()
    for _ in range(4):
        widths.append(List[UInt32]())
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var found = 0
        for f in funcs(p.module):
            if f.name != convert.TO_INT and f.name != convert.FROM_INT:
                continue
            found += 1
            for op in top_ops(f):
                var k = -1
                var w: UInt32 = 0
                if op.name == "fptosi" or op.name == "fptoui":
                    k = 0 if op.name == "fptosi" else 1
                    w = int_width(op.results[0].ty).value()
                elif op.name == "sitofp" or op.name == "uitofp":
                    k = 2 if op.name == "sitofp" else 3
                    w = int_width(f.params[0].ty).value()
                if k >= 0 and w not in widths[k]:
                    widths[k].append(w)
        assert_equal(found, 2, String("seed ", seed))
        for r in p.runs:
            if r.func == print_symbol(String(convert.FROM_INT)):
                assert_true(not r.expect and not r.defined)
    for k in range(4):
        assert_equal(len(widths[k]), len(backend_widths()))


def test_no_two_runs_share_a_function_and_its_arguments() raises:
    """Every run of a program names a different call: the stated edge runs
    keep their arguments out of the differential draws (seed 286 once ran
    `@convert.to_int` twice, on the largest finite float and a literal)."""
    for seed in range(500):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var keys = List[String]()
        for r in p.runs:
            var key = r.func
            for a in r.args:
                key += ":"
                key += a
            assert_true(
                not (key in keys),
                String("seed ", seed, ": ", r.func, " runs twice"),
            )
            keys.append(key^)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
