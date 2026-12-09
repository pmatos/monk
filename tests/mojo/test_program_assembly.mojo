"""Checks of the generated inline-assembly module (#47, #52): each seed's
`@asm.entry` is valid and deterministic, its pure block is keyed and its
observable block answered in order, and each run's stated results are what a
reading of its script, its block's types and its wrapped values gives."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.in_tree import in_tree
from monk_ir.generate.assembly import (
    ASM_STREAM,
    ENTRY,
    FAULT,
    TARGET,
    assembly_program,
)
from monk_ir.generate.rng import Rng
from monk_ir.ir.body import Op
from monk_ir.ir.module import Func, Module
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from generated import funcs, top_ops

comptime SEEDS = 200


def holds(s: String, part: String) -> Bool:
    """Whether `s` contains `part`."""
    if case .Some(_) = s.find(part):
        return True
    return False


def observable(o: Op) -> Bool:
    """Whether the asm `o` declares `observable`."""
    for a in o.attrs:
        if a.is_app("effects"):
            for e in a.args():
                if e.is_word("observable"):
                    return True
    return False


def may_ub(o: Op) -> Bool:
    """Whether the asm `o` declares `may_ub`."""
    for a in o.attrs:
        if a.is_app("effects"):
            for e in a.args():
                if e.is_word("may_ub"):
                    return True
    return False


def entry(m: Module) raises -> Func:
    """The module's `@asm.entry`."""
    for f in funcs(m):
        assert_equal(f.name, ENTRY)
        return f.copy()
    raise Error("the assembly module has no entry function")


def asm_ops(f: Func) -> List[Op]:
    """The asm blocks of `f`, in order."""
    var out = List[Op]()
    for o in top_ops(f):
        if o.name == "asm":
            out.append(o.copy())
    return out^


def width_of(f: Func) raises -> Int:
    """The result width of `f`, read from its first result type."""
    return atol(f.results[0].name[byte=1:])


def bound(w: Int) -> Int128:
    """The size of one half of `iW`."""
    return Int128(1) << Int128(w - 1)


def keyed_value(line: String) raises -> Int:
    """The value of the keyed row that `line` is."""
    var marker = "returned(values("
    var start: Int
    if case .Some(at) = line.find(marker):
        start = at + marker.byte_length()
    else:
        raise Error(String("a keyed row has no returned values: ", line))
    if case .Some(end) = line[byte=start:].find(")"):
        return atol(line[byte = start : start + end])
    raise Error(String("a keyed row does not close its values: ", line))


def scripted(script: String, twice: Bool, faults: Bool) raises -> List[String]:
    """The values that a returning run at `script` gives: the pure block's
    keyed value, the observable block's ordered answer, and the key's value
    again when the pure block runs twice. A run that faults returns none."""
    var lines = script.split("\n")
    assert_equal(lines[len(lines) - 1], "")
    var at = 0
    if faults:
        assert_true(
            lines[at] == "answer" or lines[at] == String('ub "', FAULT, '"'),
            script,
        )
        if lines[at].startswith("ub "):
            assert_equal(at, len(lines) - 2, script)
            return List[String]()
        at += 1
    assert_true(lines[at].startswith("key asm("), script)
    var key = String(lines[at])
    at += 1
    assert_equal(String(lines[at][byte=0:7]), "answer ")
    var seen = atol(lines[at][byte=7:])
    at += 1
    assert_equal(at, len(lines) - 1, script)
    var value = keyed_value(key)
    var values: List[String] = [String(value), String(seen)]
    if twice:
        values.append(String(value))
    return values^


def test_assembly_modules_are_valid_and_deterministic() raises:
    var reg = in_tree()
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed) ^ ASM_STREAM)
        var p = assembly_program(rng)
        assert_equal(len(verify(p.module, reg)), 0, String("seed ", seed))
        assert_true(Bool(p.module.target), String("seed ", seed))
        assert_equal(p.module.target.value(), TARGET, String("seed ", seed))
        var again_rng = Rng(UInt64(seed) ^ ASM_STREAM)
        var again = assembly_program(again_rng)
        assert_equal(print_module(p.module), print_module(again.module))
        assert_equal(p.sidecar(), again.sidecar())


def test_each_run_states_what_its_script_and_blocks_give() raises:
    var widths = List[String]()
    var repeats = 0
    var faults = 0
    var ub_runs = 0
    var empty_answers = 0
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed) ^ ASM_STREAM)
        var p = assembly_program(rng)
        var f = entry(p.module)
        var blocks = asm_ops(f)
        var w = width_of(f)
        if f.results[0].name not in widths:
            widths.append(f.results[0].name)
        var pure = 0
        var seen = 0
        var ub = 0
        for o in blocks:
            if may_ub(o):
                ub += 1
                assert_true(observable(o), String("seed ", seed))
            elif observable(o):
                seen += 1
            else:
                pure += 1
        assert_equal(seen, 1, String("seed ", seed))
        assert_true(pure == 1 or pure == 2, String("seed ", seed))
        var twice = pure == 2
        if twice:
            repeats += 1
        if ub > 0:
            faults += 1
        assert_equal(len(p.runs), 2, String("seed ", seed))
        assert_true(p.runs[0].args != p.runs[1].args, String("seed ", seed))
        var pure_template = String("")
        var pure_constraints = String("")
        for o in blocks:
            if not observable(o) and not may_ub(o):
                pure_template = o.attrs[1].text()
                pure_constraints = o.attrs[2].text()
                assert_equal(o.results[0].ty.name, f.results[0].name)
                assert_equal(o.operands[0], "x")
        assert_true(pure_template != "", String("seed ", seed))
        for r in p.runs:
            assert_equal(r.func, "@asm.entry")
            assert_true(not r.defined, String("seed ", seed))
            var key_lines = 0
            for line in r.world.split("\n"):
                if line.startswith("key asm("):
                    key_lines += 1
            match r.expect.value():
                case .ub():
                    assert_true(ub == 1, String("seed ", seed))
                    assert_equal(key_lines, 0, String("seed ", seed))
                    assert_equal(r.world, String('ub "', FAULT, '"\n'))
                    ub_runs += 1
                case .values(v):
                    assert_equal(key_lines, 1, String("seed ", seed))
                    var expected = scripted(r.world, twice, ub == 1)
                    if ub == 1 and r.world.startswith("answer\n"):
                        empty_answers += 1
                    assert_equal(v, expected, String("seed ", seed))
                    assert_equal(len(v), len(f.results), String("seed ", seed))
                    var key = r.world
                    assert_true(
                        holds(key, String('"', pure_template, '"')), key
                    )
                    assert_true(
                        holds(key, String('"', pure_constraints, '"')), key
                    )
                    assert_true(
                        holds(key, String("results(", f.results[0].name, ")")),
                        key,
                    )
                    assert_true(
                        holds(key, String("args(val(i8, ", r.args[0], "))")),
                        key,
                    )
                    for value in v:
                        var n = Int128(atol(value))
                        var b = bound(w)
                        assert_true(
                            n >= -b and n < b,
                            String("seed ", seed, ": ", value),
                        )
                case _:
                    raise Error("an assembly run must state its end")
    assert_equal(len(widths), 4, String(len(widths)))
    assert_true(repeats >= SEEDS // 8, String(repeats))
    assert_true(faults >= SEEDS // 8, String(faults))
    assert_true(ub_runs >= SEEDS // 8, String(ub_runs))
    assert_true(empty_answers >= SEEDS // 16, String(empty_answers))


def test_the_sidecar_spells_an_assembly_script() raises:
    var found = False
    for seed in range(64):
        var rng = Rng(UInt64(seed) ^ ASM_STREAM)
        var sidecar = assembly_program(rng).sidecar()
        if holds(sidecar, "key asm("):
            assert_true(holds(sidecar, 'world = "'), sidecar)
            assert_true(holds(sidecar, "answer "), sidecar)
            found = True
            break
    assert_true(found, "no seed of the first 64 states a keyed run")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
