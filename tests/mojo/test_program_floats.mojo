"""Checks of the float functions of generated programs (pmatos/funk#219): the port of
funk's `crates/funk-ir/tests/program_floats.rs`."""

from std.collections import Dict
from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.core.fast_math import fast_math_flags
from monk_ir.dialects.core.float_arith import float_arith_table
from monk_ir.dialects.core.float_convert import float_conversions
from monk_ir.dialects.core.float_text import read_float
from monk_ir.dialects.core.types import float_format
from monk_ir.generate.floats import FLOAT_PREFIX, MAX_FLOAT_RESULTS, MAX_NAN_OPS
from monk_ir.generate.program import Program, program
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.module import Func
from monk_ir.text.chars import print_symbol
from generated import funcs, top_ops

comptime SEEDS = 400


def nan_op(name: String) -> Bool:
    """Whether `name` is an op of a float function that may make a NaN
    choice: an arithmetic op or a conversion between float formats."""
    for o in float_arith_table():
        if o[0] == name:
            return True
    return name in float_conversions()


def choice_bits() raises -> Int:
    """The budget of a generated run, `CHOICE_BITS` in
    `scripts/harness/programs.py`."""
    var text: String
    with open("scripts/harness/programs.py", "r") as f:
        text = f.read()
    for line in text.splitlines():
        if line.startswith("CHOICE_BITS = "):
            return Int(String(line[byte=14:]).strip())
    raise Error("CHOICE_BITS in programs.py")


def programs() -> List[Program]:
    """The programs of the seeds from 0."""
    var out = List[Program]()
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        out.append(program(rng))
    return out^


def float_funcs(p: Program) -> List[Func]:
    """The float functions of `p`."""
    var out = List[Func]()
    for f in funcs(p.module):
        if f.name.startswith(FLOAT_PREFIX):
            out.append(f.copy())
    return out^


def ilog2(n: Int) -> Int:
    """The floor of the base-2 logarithm of `n`, which is not 0."""
    var k = 0
    while (n >> (k + 1)) > 0:
        k += 1
    return k


def bits_for(n: Int) -> Int:
    """`bitsFor(n)`: the bits that pick one of `n` choices."""
    return ilog2(2 * n - 1)


def test_a_float_function_stays_within_the_budget_of_a_generated_run() raises:
    """A NaN choice costs `bitsFor(1 + k)` bits on the run that tries native
    code's `k` NaNs, at most one per float result."""
    assert_true(MAX_NAN_OPS * bits_for(1 + MAX_FLOAT_RESULTS) <= choice_bits())
    var ps = programs()
    for seed in range(SEEDS):
        for f in float_funcs(ps[seed]):
            assert_equal(
                len(f.body.blocks), 1, String("seed ", seed, ": ", f.name)
            )
            var nan_ops = 0
            for o in top_ops(f):
                if nan_op(o.name):
                    nan_ops += 1
            assert_true(
                nan_ops <= MAX_NAN_OPS, String("seed ", seed, ": ", f.name)
            )
            var floats = 0
            for t in f.results:
                if float_format(t):
                    floats += 1
            assert_true(
                floats <= MAX_FLOAT_RESULTS, String("seed ", seed, ": ", f.name)
            )


def test_a_float_function_holds_only_float_ops_and_uses_every_value() raises:
    """No integer op computes on a NaN's bits, no op carries a fast-math
    flag, and every value an op defines reaches `ret`."""
    var ps = programs()
    for seed in range(SEEDS):
        for f in float_funcs(ps[seed]):
            var used = List[String]()
            var ops = top_ops(f)
            for o in ops:
                var allowed = (
                    nan_op(o.name)
                    or o.name == "const"
                    or o.name == "fcmp"
                    or o.name == "ret"
                )
                assert_true(
                    allowed, String("seed ", seed, ": ", f.name, ": ", o.name)
                )
                for flag in fast_math_flags():
                    assert_false(
                        Attr.word(flag) in o.attrs,
                        String("seed ", seed, ": ", f.name),
                    )
                used.extend(o.operands.copy())
            for o in ops:
                for d in o.results:
                    assert_true(
                        d.name in used,
                        String("seed ", seed, ": ", f.name, ": %", d.name),
                    )


def test_every_program_has_float_functions_at_both_formats_with_their_runs() raises:
    var formats = List[String]()
    var counts = Dict[String, Int]()
    var ps = programs()
    for seed in range(SEEDS):
        ref p = ps[seed]
        var fs = float_funcs(p)
        assert_true(len(fs) > 0, String("seed ", seed))
        for f in fs:
            for d in f.params:
                var fmt = float_format(d.ty)
                if fmt:
                    var key = String(fmt.value()[0], ",", fmt.value()[1])
                    if key not in formats:
                        formats.append(key)
            var symbol = print_symbol(f.name)
            var runs = 0
            for r in p.runs:
                if r.func == symbol:
                    runs += 1
                    assert_true(
                        not r.defined and not r.expect,
                        String("seed ", seed, ": ", f.name),
                    )
            assert_true(
                runs > 0, String("seed ", seed, ": ", f.name, " never runs")
            )
            for o in top_ops(f):
                counts[o.name] = counts.get(o.name, 0) + 1
    sort(formats)
    assert_true(formats == ["11,52", "8,23"], String(", ").join(formats))
    var every = List[String]()
    for o in float_arith_table():
        every.append(o[0])
    every.extend(float_conversions())
    every.append("const")
    every.append("fcmp")
    for name in every:
        var n = counts.get(name, 0)
        assert_true(n >= 20, String(n, " of ", name))


def test_float_arguments_hold_nans_infinities_and_zeros() raises:
    """The arguments often hold the values where floats go wrong."""
    var quiet = 0
    var signalling = 0
    var infinities = 0
    var zeros = 0
    var negative = 0
    for p in programs():
        for f in float_funcs(p):
            var symbol = print_symbol(f.name)
            var fmt = float_format(f.params[0].ty).value()
            var e = UInt128(fmt[0])
            var m = UInt128(fmt[1])
            for r in p.runs:
                if r.func != symbol:
                    continue
                for a in r.args:
                    var read = read_float(fmt[0], fmt[1], a)
                    assert_true(Bool(read), "a float literal")
                    var b = read.value()
                    var one = UInt128(1)
                    var exp = (b >> m) & ((one << e) - 1)
                    var mantissa = b & ((one << m) - 1)
                    var top = exp == (one << e) - 1
                    if top and mantissa == 0:
                        infinities += 1
                    elif top and (mantissa >> (m - 1)) == 1:
                        quiet += 1
                    elif top:
                        signalling += 1
                    elif exp == 0 and mantissa == 0:
                        zeros += 1
                    if (b >> (e + m)) == 1:
                        negative += 1
    var whats: List[String] = [
        "quiet NaN",
        "signalling NaN",
        "infinity",
        "zero",
        "negative",
    ]
    var ns: List[Int] = [quiet, signalling, infinities, zeros, negative]
    for i in range(len(whats)):
        assert_true(ns[i] >= 50, String(ns[i], " of ", whats[i]))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
