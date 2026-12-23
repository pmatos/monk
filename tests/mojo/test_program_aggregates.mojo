"""Checks of the aggregates passed by value in generated programs (#47,
#53): each program has `@aggregates.main`, which passes one or two
aggregates by value to `@aggregates.take`, directly or through
`call_indirect`, and sometimes gets one from `@aggregates.make` or
`@aggregates.remake` as an `sret` result. Over the seeds, the layouts take
every System V class, and the stated run's results are the arguments that
reach the callee and the first field that its store must not reach.
`test_program.mojo` checks that every program is valid."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.generate import aggregates
from monk_ir.generate.program import Expect, program
from monk_ir.generate.rng import Rng
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.module import Item
from monk_ir.text.chars import print_symbol
from generated import funcs, top_ops

comptime SEEDS = 100


def layouts(items: List[Item]) -> List[Aggregate]:
    """The aggregates' layouts that `aggregates.mojo` adds."""
    var out = List[Aggregate]()
    for item in items:
        match item:
            case .aggregate(a):
                if a.name.startswith(aggregates.PREFIX):
                    out.append(a.copy())
            case _:
                pass
    return out^


def test_every_program_passes_an_aggregate_by_value() raises:
    var two = 0
    var remade = 0
    var indirect = 0
    var memory_class = 0
    var registers = 0
    var over_16 = 0
    var pointers = 0
    var floats = 0
    var main = print_symbol(String(aggregates.MAIN))
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var ls = layouts(p.module.items)
        assert_true(len(ls) == 1 or len(ls) == 2, String("seed ", seed))
        if len(ls) == 2:
            two += 1
        for a in ls:
            if a.size > 16:
                memory_class += 1
            else:
                registers += 1
            if a.align > 16:
                over_16 += 1
            for f in a.fields:
                if f.ty.name == "ptr":
                    pointers += 1
                if f.ty.name == "f32" or f.ty.name == "f64":
                    floats += 1
        var byval = 0
        var sret = 0
        var remakes = 0
        for f in funcs(p.module):
            for i in range(len(f.params)):
                for attr in f.param_attrs_of(i):
                    if attr.app_args("byval"):
                        byval += 1
            for i in range(len(f.results)):
                for attr in f.result_attrs_of(i):
                    if attr.app_args("sret"):
                        sret += 1
            if f.name == aggregates.REMAKE:
                remakes += 1
                assert_equal(top_ops(f)[0].name, "tail_call")
            if f.name == aggregates.MAIN:
                for op in top_ops(f):
                    if op.name == "call_indirect":
                        indirect += 1
        assert_equal(byval, len(ls), String("seed ", seed))
        # `@aggregates.make`, and `@aggregates.remake` beside it.
        assert_equal(sret, len(ls) - 1 + remakes, String("seed ", seed))
        remade += remakes
        var stated = 0
        var defined = 0
        for r in p.runs:
            if r.func != main:
                continue
            if r.defined:
                defined += 1
                assert_true(not r.expect, String("seed ", seed))
            else:
                stated += 1
                var e = r.expect.value().copy()
                match e:
                    case .values(vs):
                        # The first field, loaded again after the call.
                        assert_equal(vs[len(vs) - 1], r.args[0])
                    case _:
                        assert_true(False, String("seed ", seed))
        assert_equal(stated, 1, String("seed ", seed))
        assert_equal(defined, 1, String("seed ", seed))
    for count in [two, remade, indirect, memory_class, registers]:
        assert_true(count > 10, String(count))
    for count in [over_16, pointers, floats]:
        assert_true(count > 5, String(count))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
