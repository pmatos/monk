"""Checks of the function addresses in generated programs (#47): each
program has `@functions.table`, which holds the addresses of both target
functions, returns both and calls each through `call_indirect`, and a run for
each low bit of its argument."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.generate import func_table
from monk_ir.generate.program import program
from monk_ir.generate.rng import Rng
from monk_ir.text.chars import print_symbol
from generated import funcs, top_ops

comptime SEEDS = 200


def test_the_table_holds_both_functions_in_either_order() raises:
    var names = func_table.targets()
    var swapped = 0
    var symbol = print_symbol(String(func_table.FUNCTION))
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var taken = List[String]()
        var found = 0
        var returned = List[String]()
        var calls = 0
        for f in funcs(p.module):
            if f.name in names:
                found += 1
                for op in top_ops(f):
                    if op.name == "const":
                        returned.append(String(f.name, "=", op.attrs[0].text()))
            if f.name != func_table.FUNCTION:
                continue
            assert_equal(len(f.results), 4, String("seed ", seed))
            for op in top_ops(f):
                if op.name == "funcaddr":
                    taken.append(op.attrs[0].text())
                elif op.name == "call_indirect":
                    calls += 1
        assert_equal(found, 2, String("seed ", seed))
        assert_equal(calls, 2, String("seed ", seed))
        assert_equal(len(taken), 2, String("seed ", seed))
        assert_true(taken[0] != taken[1], String("seed ", seed))
        assert_true(
            taken[0] in names and taken[1] in names, String("seed ", seed)
        )
        for i in range(2):
            assert_true(
                String(names[i], "=", i) in returned, String("seed ", seed)
            )
        if taken[0] == names[1]:
            swapped += 1
        var bits = List[Int]()
        var target_runs = 0
        for r in p.runs:
            for n in names:
                if r.func == print_symbol(n):
                    target_runs += 1
                    assert_true(r.defined, String("seed ", seed))
            if r.func == symbol:
                assert_true(r.defined and not r.expect, String("seed ", seed))
                bits.append(Int(r.args[0]) & 1)
        assert_equal(len(bits), 2, String("seed ", seed))
        assert_equal(target_runs, 2, String("seed ", seed))
        assert_true(bits[0] != bits[1], String("seed ", seed))
    assert_true(swapped > SEEDS // 4 and swapped < 3 * SEEDS // 4)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
