"""Checks of the bounded functions in generated programs: loops and
recursions that end, and the proper tail calls of a recursion, direct or
picked through the callee's `funcaddr` (#47, #54, #248)."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.generate.bounded import SAFE_PREFIX
from monk_ir.generate.program import Program, program
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.func_addr import type_attr
from monk_ir.ir.module import Func
from generated import funcs, recursion

comptime SEEDS = 400


def programs() -> List[Program]:
    """The programs of the seeds from 0."""
    var out = List[Program]()
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        out.append(program(rng))
    return out^


def test_programs_hold_functions_that_iterate_and_end() raises:
    var loops = 0
    var selves = 0
    var pairs = 0
    var ps = programs()
    for seed in range(SEEDS):
        var bounded = False
        for f in funcs(ps[seed].module):
            ref n = f.name
            if n.startswith("bounded.") or n.startswith(SAFE_PREFIX):
                bounded = True
            if ".loop" in n:
                loops += 1
            if ".self" in n:
                selves += 1
            if ".even" in n:
                pairs += 1
        assert_true(bounded, String("seed ", seed, ": no bounded function"))
    var whats: List[String] = ["loop", "recursion", "mutual recursion"]
    var ns: List[Int] = [loops, selves, pairs]
    for i in range(len(whats)):
        assert_true(ns[i] >= 50, String(ns[i], " of ", whats[i]))


def marks_a_result(f: Func) -> Bool:
    """Whether `f` marks one of its results `sext` or `zext`."""
    for attrs in f.result_attrs:
        for a in attrs:
            if a.is_word("sext") or a.is_word("zext"):
                return True
    return False


def result_markers(f: Func) -> String:
    """The attributes on `f`'s results, one `;`-ended group per result."""
    var out = String("")
    for attrs in f.result_attrs:
        for a in attrs:
            out += String(a.text(), " ")
        out += ";"
    return out^


def test_bounded_recursions_tail_call_directly_and_through_an_address() raises:
    """A bounded recursion's proper tail call names its callee, or picks it
    through the callee's `funcaddr` with the function's own parameter types;
    either may mark a result, since the callee's markers are the function's
    own (#248)."""
    var direct = 0
    var picked = 0
    var marked = 0
    var marked_picks = 0
    var ps = programs()
    for seed in range(SEEDS):
        for f in funcs(ps[seed].module):
            if not recursion(f.name):
                continue
            for b in f.body.blocks:
                # The `funcaddr` that a picked tail call uses is in its block.
                var address = String("")
                var target = String("")
                for o in b.ops:
                    if o.name == "funcaddr":
                        address = o.results[0].name
                        target = String(o.attrs[0].text())
                    elif o.name == "tail_call":
                        direct += 1
                        marked += Int(marks_a_result(f))
                    elif o.name == "tail_call_indirect":
                        var at = String("seed ", seed, ": ", f.name)
                        marked_picks += Int(marks_a_result(f))
                        assert_equal(o.operands[0], address, at)
                        var partner = f.name
                        if ".even" in f.name:
                            partner = f.name.replace(".even", ".odd")
                        elif ".odd" in f.name:
                            partner = f.name.replace(".odd", ".even")
                        assert_equal(target, partner, at)
                        # A pick must match the caller's result markers.
                        var found = False
                        for g in funcs(ps[seed].module):
                            if g.name == partner:
                                found = True
                                assert_equal(
                                    result_markers(g), result_markers(f), at
                                )
                        assert_true(found, at)
                        var params = (
                            o.attrs[0].app_args("params").value().copy()
                        )
                        assert_equal(len(params), len(f.params), at)
                        for i in range(len(params)):
                            assert_equal(
                                params[i].text(),
                                type_attr(f.params[i].ty).text(),
                                at,
                            )
                        assert_equal(len(o.operands), len(f.params) + 1, at)
                        picked += 1
    assert_true(direct >= 50, String(direct, " direct tail calls"))
    assert_true(picked >= 25, String(picked, " picked tail calls"))
    assert_true(marked >= 10, String(marked, " direct ones with markers"))
    assert_true(
        marked_picks >= 10, String(marked_picks, " picked ones with markers")
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
