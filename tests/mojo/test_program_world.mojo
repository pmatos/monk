"""Checks of the generated module that calls the world (#47): each seed's
`@world.exchange` is valid and calls `@world.reply` once, directly or
through its `funcaddr`, and the stated results of each run are those that
a reading of its script gives."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.in_tree import in_tree
from monk_ir.generate.program import Run, sidecar_of
from monk_ir.generate.rng import Rng
from monk_ir.generate.world import FOREIGN, FUNCTION, world_program
from monk_ir.ir.module import Module
from monk_ir.text.chars import print_symbol
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from generated import funcs, top_ops

comptime SEEDS = 200


def scripted(script: String) raises -> List[String]:
    """The values that a run at `script` returns: the reply and the byte
    that the store action writes."""
    var lines = script.split("\n")
    assert_equal(len(lines), 3)
    assert_true(lines[0].startswith("answer "))
    assert_true(lines[1].startswith("store 0 0 0x"))
    assert_equal(lines[2], "")
    var byte = atol(lines[1][byte=12:], 16)
    return [String(lines[0][byte=7:]), String(byte)]


def test_world_modules_are_valid_and_deterministic() raises:
    var reg = in_tree()
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = world_program(rng)
        assert_equal(len(verify(p.module, reg)), 0, String("seed ", seed))
        var again_rng = Rng(UInt64(seed))
        var again = world_program(again_rng)
        assert_equal(print_module(p.module), print_module(again.module))
        assert_equal(p.sidecar(), again.sidecar())


def declaration_text(m: Module) -> String:
    """The line of `m`'s text that declares `@world.reply`."""
    for line in print_module(m).split("\n"):
        if (
            line.startswith("extern ")
            and String(print_symbol(String(FOREIGN)), "(") in line
        ):
            return String(line)
    return ""


def test_each_run_states_what_its_script_gives() raises:
    var variadic = 0
    var nocallback = 0
    var markers = 0
    var indirect = 0
    var widths = List[String]()
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = world_program(rng)
        var head = declaration_text(p.module)
        assert_true(head != "", String("seed ", seed))
        if "..." in head:
            variadic += 1
        if "nocallback" in head:
            nocallback += 1
        if "sext" in head or "zext" in head:
            markers += 1
        var calls = 0
        for f in funcs(p.module):
            assert_equal(f.name, FUNCTION)
            var w = f.results[0].name
            if w not in widths:
                widths.append(w)
            var address = String("")
            for o in top_ops(f):
                if o.name == "funcaddr":
                    assert_equal(o.attrs[0].text(), FOREIGN)
                    address = o.results[0].name
                if o.name == "call":
                    assert_equal(o.attrs[0].text(), FOREIGN)
                    calls += 1
                if o.name == "call_indirect":
                    assert_equal(o.operands[0], address, String("seed ", seed))
                    var params = o.attrs[0].app_args("params").value().copy()
                    var arity = 3 if "..." in head else 2
                    assert_equal(len(params), arity, String("seed ", seed))
                    var results = o.attrs[1].app_args("results").value().copy()
                    assert_equal(len(results), 1)
                    assert_equal(results[0].text(), w)
                    indirect += 1
                    calls += 1
        assert_equal(calls, 1, String("seed ", seed))
        assert_equal(len(p.runs), 2)
        assert_true(p.runs[0].args != p.runs[1].args)
        for r in p.runs:
            assert_equal(r.func, print_symbol(String(FUNCTION)))
            assert_true(not r.defined)
            match r.expect.value():
                case .values(v):
                    assert_true(v == scripted(r.world), String("seed ", seed))
                case _:
                    raise Error("a world run must return")
    for n in [variadic, nocallback, markers, indirect]:
        assert_true(n >= SEEDS // 8 and n <= SEEDS - SEEDS // 8, String(n))
    assert_equal(len(widths), 4)


def test_the_sidecar_spells_a_world_script() raises:
    var runs: List[Run] = [
        Run("@f", ["1"], 7, None, False, None, "answer 2\nanswer\n"),
    ]
    assert_equal(
        sidecar_of(runs),
        (
            'tests = [\n  { func = "@f", args = ["1"], fuel = 7, world ='
            ' "answer 2\\u000aanswer\\u000a" },\n]\n'
        ),
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
