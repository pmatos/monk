"""Target declarations, validation and effect summaries of inline assembly."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.summary import Summaries
from common import diagnostics, parse_err, parse_ok
from koan_checks import messages, round_trips


def block(declaration: String, tag: String, effects: String) -> String:
    return String(
        declaration,
        'func @f(%x: i32) -> i32 {\n^e:\n  %r: i32 = asm "',
        tag,
        '" "identity" "=r,r" clobbers("cc") ',
        effects,
        " %x @0\n  ret %r @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )


def test_declared_effects_reach_the_function_summary() raises:
    var examples: List[Tuple[String, String]] = [
        ("effects()", "pure"),
        ("effects(reads(0), may_poison)", "reads(0),may-poison"),
        ("effects(writes(all), observable)", "writes(*),observable"),
        (
            "effects(all)",
            "reads(*),writes(*),allocates(*),may-ub,may-poison,observable",
        ),
    ]
    for example in examples:
        var text = block('target "host"\n\n', "host", example[0])
        round_trips(text)
        assert_equal(len(diagnostics(text)), 0)
        var m = parse_ok(text)
        var summaries = Summaries(m.items, core_registry())
        assert_equal(String(summaries.summary("f").value()), example[1])


def test_a_nested_block_uses_its_own_target() raises:
    var text = (
        'target "host"\n\nmodule @device() {\n  target "spirv64"\n\n  func @g()'
        ' {\n  ^e:\n    asm "spirv64" "" "" clobbers() effects() @0\n    ret'
        " @0\n  }\n\n}\n\nlocs {\n  @0 = unknown\n}\n"
    )
    round_trips(text)
    assert_equal(len(diagnostics(text)), 0)
    var missing = text.replace('  target "spirv64"\n\n', "")
    assert_equal(
        messages(missing),
        ["asm requires a target declaration in its enclosing module"],
    )
    var wrong = text.replace('target "spirv64"', 'target "host"')
    assert_equal(
        messages(wrong),
        ['asm target "spirv64" differs from enclosing module target "host"'],
    )
    assert_true(parse_ok(text) != parse_ok(missing))


def test_bad_effects_and_undeclared_memories_are_distinguished() raises:
    for bad in [
        "effects(control)",
        "effects(reads(-1))",
        "effects(writes(16777216))",
        "unused()",
    ]:
        var e = parse_err(block('target "host"\n\n', "host", bad))
        assert_true("asm" in e.reason, e.reason)
    var text = block('target "host"\n\n', "host", "effects(reads(1))")
    assert_equal(len(diagnostics(text)), 1)
    var layout = "layout memory(1, unit(8), pointer(64), little)\n\n"
    assert_equal(
        len(diagnostics(text.replace("func @f", layout + "func @f"))), 0
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
