"""The field address `fieldaddr` (pmatos/funk#236), on the texts of
`lean/KoanTest/FieldAddr.lean`, so the two parsers read the same op and
the two validators accept and reject the same uses: the op reads back and
prints as itself, and validation checks that its layout is one of its
table's, of its pointer's memory, that its field is one of the layout's,
and that only a repeated field takes an index, in memory 0 and in a memory
of 16-bit units. The port of funk's `crates/funk-ir/tests/field_addr.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from common import diagnostics, parse_ok, rejects
from monk_ir.text.printer import print_module

comptime LAYOUTS = (
    "aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, ptr)"
    " {\n}\n\n"
    + "aggregate @i24s() memory(0) size(16) align(4) field(0, i24, 4) {\n}\n\n"
    + "aggregate @wide() memory(1) size(4) align(2) field(0, ptr(1)) field(2,"
    " i16, 1) {\n}\n\n"
)
"""The layouts of every module here."""

comptime MEM16 = "layout memory(1, unit(16), pointer(32), little)\n\n"
"""A data layout with a memory 1 of 16-bit units."""


def valid(text: String) raises:
    """Asserts that `text` parses and verifies with no diagnostic."""
    var ds = diagnostics(text)
    var shown = String()
    for d in ds:
        shown += String(d, "\n")
    assert_equal(len(ds), 0, String(shown, text))


def ptr_of(n: UInt32) -> String:
    """The pointer type of memory `n`."""
    if n == 0:
        return "ptr"
    return String("ptr(", n, ")")


def module(n: UInt32, body: String) -> String:
    """A module with the layouts above, and a function of the body `body`
    that takes a pointer `%p` of memory `n` and an index `%k`, and
    returns the pointer `%q`."""
    var ptr = ptr_of(n)
    return String(
        MEM16,
        LAYOUTS,
        "func @f(%p: ",
        ptr,
        ", %k: i32) -> ",
        ptr,
        " {\n^entry:\n  ",
        body,
        "\n  ret %q @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )


def test_fieldaddr_reads_back_as_written() raises:
    var cases: List[Tuple[UInt32, String]] = [
        (UInt32(0), "%q: ptr = fieldaddr @pair 1 %p @0"),
        (UInt32(0), "%q: ptr = fieldaddr @i24s 0 %p, %k @0"),
        (UInt32(1), "%q: ptr(1) = fieldaddr @wide 1 %p, %k @0"),
    ]
    for c in cases:
        var text = module(c[0], c[1])
        assert_equal(print_module(parse_ok(text)), text)


def test_validation_accepts_a_field_or_an_element_of_the_tables_layouts() raises:
    valid(module(0, "%q: ptr = fieldaddr @pair 0 %p @0"))
    valid(module(0, "%q: ptr = fieldaddr @pair 1 %p @0"))
    valid(module(0, "%q: ptr = fieldaddr @i24s 0 %p, %k @0"))
    # A repeated field named with no index gives its first element.
    valid(module(0, "%q: ptr = fieldaddr @i24s 0 %p @0"))
    valid(module(1, "%q: ptr(1) = fieldaddr @wide 0 %p @0"))
    valid(module(1, "%q: ptr(1) = fieldaddr @wide 1 %p, %k @0"))


def test_validation_rejects_a_layout_or_field_the_op_cannot_name() raises:
    _ = rejects(
        module(0, "%q: ptr = fieldaddr @none 0 %p @0"),
        "fieldaddr @none names no aggregate's layout",
    )
    _ = rejects(
        module(0, "%q: ptr = fieldaddr @f 0 %p @0"),
        "fieldaddr @f names no aggregate's layout",
    )
    _ = rejects(
        module(0, "%q: ptr = fieldaddr @pair 2 %p @0"),
        "fieldaddr @pair 2 names no field: @pair has 2 fields",
    )
    _ = rejects(
        module(0, "%q: ptr = fieldaddr @pair 1 %p, %k @0"),
        "fieldaddr @pair 1 takes an index, but the field is not repeated",
    )
    _ = rejects(
        module(0, "%q: ptr = fieldaddr @wide 0 %p @0"),
        (
            "fieldaddr @wide is a layout of memory 1, but its pointer is of"
            " memory 0"
        ),
    )
    _ = rejects(
        module(1, "%q: ptr(1) = fieldaddr @pair 0 %p @0"),
        (
            "fieldaddr @pair is a layout of memory 0, but its pointer is of"
            " memory 1"
        ),
    )


def nested(outer: String, inner: String) -> String:
    """A module with `@out`, and a nested module `@dev` with `@in` and a
    function that names `inner`; its `@f` names `outer`."""
    return String(
        "aggregate @out() memory(0) size(8) align(8) field(0, i64) {\n}\n\n",
        "module @dev() {\n  aggregate @in() memory(0) size(4) align(4)",
        " field(0, i32) {\n  }\n\n",
        "  func @g(%p: ptr) -> ptr {\n  ^entry:\n    %q: ptr = fieldaddr ",
        inner,
        " 0 %p @0\n    ret %q @0\n  }\n\n}\n\n",
        "func @f(%p: ptr) -> ptr {\n^entry:\n  %q: ptr = fieldaddr ",
        outer,
        " 0 %p @0\n  ret %q @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )


def test_an_op_names_only_the_layouts_of_its_own_table() raises:
    valid(nested("@out", "@in"))
    _ = rejects(
        nested("@in", "@in"), "fieldaddr @in names no aggregate's layout"
    )
    _ = rejects(
        nested("@out", "@out"), "fieldaddr @out names no aggregate's layout"
    )


def test_an_op_names_the_first_layout_of_its_symbol_whatever_else_shares_it() raises:
    # The module is invalid for its two items @pair, but the op names the
    # layout, as `SymbolTable.layouts` gives it in Lean.
    var text = module(0, "%q: ptr = fieldaddr @pair 1 %p @0").replace(
        "locs {", "func @pair() {\n^entry:\n  ret @0\n}\n\nlocs {"
    )
    var found = diagnostics(text)
    assert_true(len(found) > 0, text)
    var shown = String()
    for d in found:
        shown += String(d, "\n")
    for d in found:
        assert_true("fieldaddr" not in d.message, shown)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
