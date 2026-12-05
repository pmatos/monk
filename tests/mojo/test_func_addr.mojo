"""The address of a function `funcaddr` (#48), on the texts of
`lean/KoanTest/FuncAddr.lean`, so the two parsers read the same op and the
two validators accept and reject the same uses: the op reads back and
prints as itself, and validation checks that its symbol names a function of
its own table and that its result is a pointer of memory 0. The port of
funk's `crates/funk-ir/tests/func_addr.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from common import diagnostics, parse_ok, rejects
from monk_ir.text.printer import print_module

comptime ITEMS = (
    "layout memory(1, unit(16), pointer(32), little)\n\n"
    + "global @msg() size(1) align(1) {\n}\n\n"
    + "aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8,"
    " ptr) {\n}\n\n"
    + "extern @ext() {\n}\n\n"
)
"""The items of every module here beside its functions."""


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
    """A module with the items above, and a function `@f` of the body
    `body` that returns the pointer `%q` of memory `n`."""
    return String(
        ITEMS,
        "func @f() -> ",
        ptr_of(n),
        " {\n^entry:\n  ",
        body,
        "\n  ret %q @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )


def test_funcaddr_reads_back_as_written() raises:
    var cases: List[Tuple[UInt32, String]] = [
        (UInt32(0), "%q: ptr = funcaddr @f @0"),
        (UInt32(0), '%q: ptr = funcaddr @"a b" @0'),
        (UInt32(1), "%q: ptr(1) = funcaddr @f @0"),
    ]
    for c in cases:
        var text = module(c[0], c[1])
        assert_equal(print_module(parse_ok(text)), text)


def test_validation_accepts_a_function_of_the_table_in_memory_0() raises:
    valid(module(0, "%q: ptr = funcaddr @f @0"))


def test_validation_accepts_an_external_declaration_of_the_table() raises:
    valid(module(0, "%q: ptr = funcaddr @ext @0"))


def test_validation_rejects_a_symbol_that_names_no_function() raises:
    var symbols: List[String] = ["@none", "@msg", "@pair"]
    for s in symbols:
        _ = rejects(
            module(0, String("%q: ptr = funcaddr ", s, " @0")),
            String("op funcaddr refers to ", s, ", which names no function"),
        )


def test_validation_rejects_a_result_of_another_memory() raises:
    _ = rejects(
        module(1, "%q: ptr(1) = funcaddr @f @0"),
        "funcaddr @f gives a pointer of memory 0, where functions are, but its"
        + " result is a pointer of memory 1",
    )


def nested(outer: String, inner: String) -> String:
    """A module with `@out`, and a nested module `@dev` with `@in` and a
    function that names `inner`; its `@f` names `outer`."""
    return String(
        "func @out() {\n^e:\n  ret @0\n}\n\n",
        "module @dev() {\n  func @in() {\n  ^e:\n    ret @0\n  }\n\n",
        "  func @g() -> ptr {\n  ^e:\n    %q: ptr = funcaddr ",
        inner,
        " @0\n    ret %q @0\n  }\n\n}\n\n",
        "func @f() -> ptr {\n^e:\n  %q: ptr = funcaddr ",
        outer,
        " @0\n  ret %q @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )


def test_an_op_names_only_the_functions_of_its_own_table() raises:
    valid(nested("@out", "@in"))
    _ = rejects(
        nested("@in", "@in"),
        "op funcaddr refers to @in, which names no function",
    )
    _ = rejects(
        nested("@out", "@out"),
        "op funcaddr refers to @out, which names no function",
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
