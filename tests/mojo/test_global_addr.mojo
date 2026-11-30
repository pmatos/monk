"""The address of a global `globaladdr` (pmatos/funk#237), on the texts of
`lean/KoanTest/GlobalAddr.lean`, so the two parsers read the same op and
the two validators accept and reject the same uses: the op reads back and
prints as itself, and validation checks that its symbol names a global of
its own table, of its result's memory, in memory 0 and in a memory of
16-bit units. The port of funk's `crates/funk-ir/tests/global_addr.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from common import diagnostics, parse_ok, rejects
from monk_ir.text.printer import print_module

comptime GLOBALS = (
    "global @msg() size(8) align(1) const units(104, 105, 0) {\n}\n\n"
    + "global @wide() memory(1) size(4) align(2) {\n}\n\n"
    + "aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8,"
    " ptr) {\n}\n\n"
)
"""The globals of every module here, and a layout."""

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
    """A module with the globals above, and a function of the body `body`
    that returns the pointer `%q` of memory `n`."""
    return String(
        MEM16,
        GLOBALS,
        "func @f() -> ",
        ptr_of(n),
        " {\n^entry:\n  ",
        body,
        "\n  ret %q @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )


def test_globaladdr_reads_back_as_written() raises:
    var cases: List[Tuple[UInt32, String]] = [
        (UInt32(0), "%q: ptr = globaladdr @msg @0"),
        (UInt32(1), "%q: ptr(1) = globaladdr @wide @0"),
        (UInt32(0), '%q: ptr = globaladdr @"a b" @0'),
    ]
    for c in cases:
        var text = module(c[0], c[1])
        assert_equal(print_module(parse_ok(text)), text)


def test_validation_accepts_a_global_of_the_table_in_its_memory() raises:
    valid(module(0, "%q: ptr = globaladdr @msg @0"))
    valid(module(1, "%q: ptr(1) = globaladdr @wide @0"))


def test_validation_rejects_a_symbol_the_op_cannot_name() raises:
    _ = rejects(
        module(0, "%q: ptr = globaladdr @none @0"),
        "globaladdr @none names no global of its table",
    )
    _ = rejects(
        module(0, "%q: ptr = globaladdr @f @0"),
        "globaladdr @f names no global of its table",
    )
    _ = rejects(
        module(0, "%q: ptr = globaladdr @pair @0"),
        "globaladdr @pair names no global of its table",
    )
    _ = rejects(
        module(0, "%q: ptr = globaladdr @wide @0"),
        "globaladdr @wide is a global of memory 1, but its result is a pointer"
        + " of memory 0",
    )
    _ = rejects(
        module(1, "%q: ptr(1) = globaladdr @msg @0"),
        "globaladdr @msg is a global of memory 0, but its result is a pointer"
        + " of memory 1",
    )


def nested(outer: String, inner: String) -> String:
    """A module with `@out`, and a nested module `@dev` with `@in` and a
    function that names `inner`; its `@f` names `outer`."""
    return String(
        "global @out() size(8) align(8) {\n}\n\n",
        "module @dev() {\n  global @in() size(4) align(4) {\n  }\n\n",
        "  func @g() -> ptr {\n  ^entry:\n    %q: ptr = globaladdr ",
        inner,
        " @0\n    ret %q @0\n  }\n\n}\n\n",
        "func @f() -> ptr {\n^entry:\n  %q: ptr = globaladdr ",
        outer,
        " @0\n  ret %q @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )


def test_an_op_names_only_the_globals_of_its_own_table() raises:
    valid(nested("@out", "@in"))
    _ = rejects(
        nested("@in", "@in"), "globaladdr @in names no global of its table"
    )
    _ = rejects(
        nested("@out", "@out"), "globaladdr @out names no global of its table"
    )


def test_an_op_names_the_first_global_of_its_symbol_whatever_else_shares_it() raises:
    # The module is invalid for its two items @msg, but the op names the
    # global, as `SymbolTable.globalMems` gives it in Lean.
    var text = module(0, "%q: ptr = globaladdr @msg @0").replace(
        "locs {", "func @msg() {\n^entry:\n  ret @0\n}\n\nlocs {"
    )
    var found = diagnostics(text)
    assert_true(len(found) > 0, text)
    var shown = String()
    for d in found:
        shown += String(d, "\n")
    for d in found:
        assert_true("globaladdr" not in d.message, shown)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
