"""Checks of the fast-math flags in generated programs (#47): each program
has `@flags.op`, whose stated run passes a value that one of its flags
forbids, and which carries each flag in some programs."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.float_text import read_float
from monk_ir.dialects.core.types import float_format
from monk_ir.generate import flags
from monk_ir.generate.program import program
from monk_ir.generate.rng import Rng
from monk_ir.text.chars import print_symbol
from generated import funcs, top_ops

comptime SEEDS = 200


def test_the_stated_run_passes_a_forbidden_value() raises:
    var symbol = print_symbol(String(flags.FUNCTION))
    var counts = List[Int](length=3, fill=0)
    var names: List[String] = ["nnan", "ninf", "nsz"]
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var held = List[String]()
        var fmt = Optional[Tuple[UInt32, UInt32]]()
        for f in funcs(p.module):
            if f.name != flags.FUNCTION:
                continue
            fmt = float_format(f.params[0].ty)
            var ops = top_ops(f)
            for a in ops[0].attrs:
                held.append(a.text())
            assert_equal(ops[1].name, "fcmp")
            var compared = List[String]()
            for a in ops[1].attrs:
                if a.text() == "nsz":
                    raise Error("fcmp carries no nsz")
                compared.append(a.text())
            var both: List[String] = ["nnan", "ninf"]
            for flag in both:
                assert_equal(
                    flag in held, flag in compared, String("seed ", seed)
                )
        assert_true(Bool(fmt), String("seed ", seed, ": no @flags.op"))
        for i in range(3):
            if names[i] in held:
                counts[i] += 1
        var e = fmt.value()[0]
        var m = fmt.value()[1]
        var stated = 0
        for r in p.runs:
            if r.func != symbol or not r.expect:
                continue
            stated += 1
            var b = read_float(e, m, r.args[0]).value()
            var exp_ones = ((UInt128(1) << UInt128(e)) - 1) << UInt128(m)
            var nan = (
                b & exp_ones == exp_ones
                and b & ((UInt128(1) << UInt128(m)) - 1) != 0
            )
            var inf = b & ((UInt128(1) << UInt128(e + m)) - 1) == exp_ones
            assert_true(
                (nan and "nnan" in held) or (inf and "ninf" in held),
                String("seed ", seed),
            )
            match r.expect.value():
                case .values(v):
                    var want: List[String] = ["poison", "poison"]
                    assert_equal(v, want)
                case _:
                    raise Error("@flags.op must return")
        assert_equal(stated, 1, String("seed ", seed))
    for i in range(3):
        assert_true(counts[i] > SEEDS // 4, String(names[i]))
        assert_true(counts[i] < SEEDS, String(names[i]))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
