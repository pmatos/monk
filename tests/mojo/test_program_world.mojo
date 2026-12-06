"""Checks of the generated module that calls the world (#47): each seed's
`@world.exchange` is valid and calls `@world.reply` once, directly or
through its `funcaddr`, and the stated results of each run are those that
a reading of its script and of the callback's constant gives."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.in_tree import in_tree
from monk_ir.generate.program import Run, sidecar_of
from monk_ir.generate.rng import Rng
from monk_ir.generate.world import (
    CALLBACK,
    FOREIGN,
    FUNCTION,
    world_program,
)
from monk_ir.ir.module import Module
from monk_ir.text.chars import print_symbol
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from generated import funcs, top_ops

comptime SEEDS = 200


def wrap_i8(v: Int) -> Int:
    """`v` wrapped to `i8` and read as signed."""
    var b = v & 255
    return b - 256 if b > 127 else b


def stored(line: StringSpan) raises -> Int:
    """The byte that the `store 0 0 0xNN` action `line` writes."""
    assert_true(line.startswith("store 0 0 0x"))
    return atol(line[byte=12:], 16)


def scripted(script: String, input: Int, bump: Int) raises -> List[String]:
    """The values that a run on `input` at `script` returns: the reply,
    then the byte that the store action writes or, when the world calls
    `@world.bump` back, the byte it finds plus the callback's constant.
    A callback script is what a module that exports `@world.bump` takes,
    and only that."""
    var lines = script.split("\n")
    assert_equal(lines[len(lines) - 1], "")
    if lines[0].startswith("callback "):
        assert_true(bump != 0)
        assert_equal(
            lines[0],
            String("callback ", print_symbol(String(CALLBACK)), " ptr(0, 0)"),
        )
        var before = input
        if len(lines) == 4:
            before = stored(lines[1])
        else:
            assert_equal(len(lines), 3)
        var answer = lines[len(lines) - 2]
        assert_true(answer.startswith("answer "))
        return [String(answer[byte=7:]), String(wrap_i8(before + bump))]
    assert_equal(bump, 0)
    assert_equal(len(lines), 3)
    assert_true(lines[0].startswith("answer "))
    return [String(lines[0][byte=7:]), String(stored(lines[1]))]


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
    var callbacks = 0
    var primed = 0
    var wrapped = 0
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
        var bump = 0
        for f in funcs(p.module):
            if f.name == CALLBACK:
                callbacks += 1
                assert_true("nocallback" not in head, String("seed ", seed))
                for o in top_ops(f):
                    if o.name == "const":
                        bump = atol(o.attrs[0].text())
                continue
            assert_equal(f.name, FUNCTION)
            var w = f.results[0].name
            if w not in widths:
                widths.append(w)
            var address = String("")
            for o in top_ops(f):
                if o.name == "call_indirect":
                    assert_true(address != "", String("seed ", seed))
                if o.name == "funcaddr":
                    assert_equal(o.attrs[0].text(), FOREIGN)
                    address = o.results[0].name
                if o.name == "call":
                    assert_equal(o.attrs[0].text(), FOREIGN)
                    calls += 1
                if o.name == "call_indirect":
                    assert_equal(o.operands[0], address, String("seed ", seed))
                    var params = o.attrs[0].app_args("params").value().copy()
                    var spelled: List[String] = ["ptr", "i8"]
                    if "..." in head:
                        spelled.append("i8")
                    assert_equal(
                        len(params), len(spelled), String("seed ", seed)
                    )
                    for i in range(len(spelled)):
                        assert_equal(params[i].text(), spelled[i])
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
                    assert_true(
                        v == scripted(r.world, atol(r.args[0]), bump),
                        String("seed ", seed),
                    )
                    if r.world.startswith("callback "):
                        if "store " in r.world:
                            primed += 1
                        if v[1].startswith("-"):
                            wrapped += 1
                case _:
                    raise Error("a world run must return")
    for n in [variadic, nocallback, markers, indirect, callbacks]:
        assert_true(n >= SEEDS // 8 and n <= SEEDS - SEEDS // 8, String(n))
    assert_equal(len(widths), 4)
    assert_true(primed >= SEEDS // 16, String(primed))
    assert_true(wrapped >= SEEDS // 16, String(wrapped))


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
