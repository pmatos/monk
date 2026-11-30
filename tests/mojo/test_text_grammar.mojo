"""Tests of monk_ir.text.grammar: the test of funk's `text/grammar.rs`."""

from std.testing import assert_equal, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.ir.module import Func
from monk_ir.text.parse import parse


def test_parsed_lists_hold_no_spare_room() raises:
    """The lists of results and regions that the parser fills hold no
    spare room, as a module has one of each per op."""
    var text = String(
        "func @f() {\n^e:\n  %v: i8 = const 1 @0\n  ret {\n  ^r:\n    ",
        "ret %v @0\n  } @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )
    var m = parse(text, core_registry())
    var f: Func
    match m.items[0]:
        case .func(g):
            f = g.copy()
        case _:
            raise Error("a function")
    ref ops = f.body.blocks[0].ops
    assert_equal(len(ops), 2)
    ref def_ = ops[0]
    ref owner = ops[1]
    assert_equal(len(def_.results), 1)
    assert_equal(def_.results.capacity(), 1)
    assert_equal(def_.regions.capacity(), 0)
    assert_equal(len(owner.regions), 1)
    assert_equal(owner.regions.capacity(), 1)
    assert_equal(
        f.body.inner[owner.regions[0]].blocks[0].ops[0].regions.capacity(), 0
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
