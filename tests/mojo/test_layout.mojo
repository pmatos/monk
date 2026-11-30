"""A module's data layout (ADR-2026-11-12-1821), on the texts of
`lean/KoanTest/Layout.lean`, so the two parsers reject each malformed
entry at the same place and the two validators give the same problems:
the text reads back and prints as itself, an entry that does not decode
is a parse error at the entry, and validation checks the entries and the
memories that each type names, nested modules included. The port of
funk's `crates/funk-ir/tests/layout.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.ir.layout import BIG, MemLayout
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from common import diagnostics, one_func, parse_err, parse_ok
from koan_checks import assert_messages, messages, round_trips, shown


def with_layout(l: String, f: String) -> String:
    """The module of the item `f` with the data layout `l`."""
    return String("layout ", l, "\n\n", one_func(f))


comptime PTR1 = "func @f(%p: ptr(1)) -> ptr(1) {\n^e:\n  ret %p @0\n}\n"
comptime MEM1 = "memory(1, unit(8), pointer(32), little)"


def undeclared(n: UInt32) -> String:
    """The message about a type that names the memory `n`, which the data
    layout does not declare."""
    return String(
        "a type names memory ", n, ", which the data layout does not declare"
    )


def test_layouts_read_back_as_written() raises:
    round_trips(with_layout(MEM1, PTR1))
    round_trips(
        with_layout(
            (
                "memory(0, unit(16), pointer(32), little, align(1)), "
                "memory(7, unit(8), pointer(64), big, nonintegral), "
                "memory(1, unit(8), pointer(32), little, align(2), nonintegral)"
            ),
            PTR1,
        )
    )
    round_trips(String("dialects toy\n\n", with_layout(MEM1, PTR1)))
    var m = parse_ok(
        with_layout(
            "memory(7, unit(16), pointer(24), big, align(4), nonintegral)", PTR1
        )
    )
    var want = MemLayout(7, 16, 24, BIG, Optional(UInt32(4)), True)
    assert_equal(len(m.layout), 1)
    assert_true(m.layout[0] == want, String(m.layout[0]))


def test_entries_that_do_not_decode_fail_at_the_entry() raises:
    var entries: List[String] = [
        "memory(1)",
        "memory(1, unit(8), pointer(32), middle)",
        "memory(16777216, unit(8), pointer(32), little)",
        "memory(-1, unit(8), pointer(32), little)",
        "memory(1, unit(8), pointer(16777216), little)",
        "memory(1, pointer(32), unit(8), little)",
        "memory(1, unit(8), pointer(32), little, nonintegral, align(2))",
        "memory(1, unit(8), pointer(32), little, align)",
    ]
    for entry in entries:
        var e = parse_err(with_layout(entry, PTR1))
        var context = String(entry, ": ", e)
        assert_equal(e.pos.line, 1, context)
        assert_equal(e.pos.col, 8, context)
        assert_true("not an entry of the data layout" in e.reason, context)
    var e = parse_err(with_layout(String(MEM1, ", mem(2)"), PTR1))
    assert_equal(e.pos.line, 1, String(e))
    assert_equal(e.pos.col, 49, String(e))
    e = parse_err(String("layout\n\n", one_func(PTR1)))
    assert_equal(e.pos.line, 3, String(e))
    assert_equal(e.pos.col, 6, String(e))
    assert_true("an item or the location table" in e.reason, String(e))
    _ = parse_err(
        String("layout ", MEM1, "\n\ndialects toy\n\n", one_func(PTR1))
    )
    _ = parse_err(
        one_func(String("module @dev() {\n  layout ", MEM1, "\n\n}\n"))
    )


def test_validation_checks_the_layout_and_its_memories() raises:
    assert_messages(messages(with_layout(MEM1, PTR1)), [])
    assert_messages(messages(one_func(PTR1)), [undeclared(1)])
    assert_messages(
        messages(with_layout("memory(2, unit(8), pointer(32), little)", PTR1)),
        [undeclared(1)],
    )
    assert_messages(
        messages(
            with_layout(
                "memory(0, unit(8), pointer(32), little)",
                "func @f(%p: ptr) {\n^e:\n  ret @0\n}\n",
            )
        ),
        [],
    )
    assert_messages(
        messages(with_layout("memory(1, unit(8), pointer(32), big)", PTR1)),
        [
            "data layout: memory 1 is big-endian: M1 admits only"
            " little-endian memories"
        ],
    )
    assert_messages(
        messages(
            with_layout(
                "memory(1, unit(0), pointer(0), little, align(3))", PTR1
            )
        ),
        [
            (
                "data layout: memory 1 has a unit of 0 bits: a unit has 1 to"
                " 16777215 bits"
            ),
            (
                "data layout: memory 1 has pointers of 0 bits: a pointer has 1"
                " to 16777215 bits"
            ),
            (
                "data layout: memory 1 aligns its pointers to 3 units: an"
                " alignment is a power of two no larger than 16777215"
            ),
        ],
    )
    assert_messages(
        messages(with_layout(String(MEM1, ", ", MEM1), PTR1)),
        ["data layout: memory 1 is declared more than once"],
    )
    assert_messages(
        messages(
            with_layout(
                (
                    "memory(1, unit(16), pointer(16), little, align(1),"
                    " nonintegral)"
                ),
                PTR1,
            )
        ),
        [],
    )


def test_a_nested_module_uses_the_layout_of_the_module_that_holds_it() raises:
    var nested = (
        "module @dev() {\n  func @g(%p: ptr(1)) {\n  ^e:\n    ret @0\n "
        " }\n\n}\n"
    )
    assert_messages(messages(with_layout(MEM1, nested)), [])
    var ds = diagnostics(one_func(nested))
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(ds[0].message, undeclared(1))
    assert_true(ds[0].func == Optional(String("g")), shown(ds))


def test_a_builder_declares_memories_without_text() raises:
    var entry = MemLayout.default()
    entry.mem = 3
    var m = parse_ok(one_func("func @f(%p: ptr(3)) {\n^e:\n  ret @0\n}\n"))
    assert_true(len(verify(m, core_registry())) > 0)
    m = m^.memory(entry^)
    var ds = verify(m, core_registry())
    assert_equal(len(ds), 0, shown(ds))
    assert_true(
        print_module(m).startswith(
            "layout memory(3, unit(8), pointer(64), little)\n\nfunc"
        )
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
