"""Validation errors on modules that parse: every rule of `Module.Valid`
that a text of the tracer subset can break, each with a negative test
(`lean/Koan/Validation/Rules.lean`, `lean/Koan/Core/Validation.lean`). The
port of funk's `crates/funk-ir/tests/verify_text.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.ir.location import LocRef
from monk_ir.verify.diagnostic import Diagnostic
from common import diagnostics, one_func, rejects
from koan_checks import shown


def func(lines: List[String]) -> String:
    """A function `@f(%a: i32) -> i32` with these lines in its body."""
    var body = String()
    for l in lines:
        body += String(l, "\n")
    return one_func(String("func @f(%a: i32) -> i32 {\n", body, "}\n"))


def at_op(block: String, index: Int, message: String) -> Diagnostic:
    """A diagnostic about the op at `index` of block `block` of `@f`, at
    `@0`."""
    return Diagnostic(
        message,
        Optional(String("f")),
        Optional(block),
        Optional(index),
        Optional(LocRef(0)),
    )


def rejected(lines: List[String], want: List[Diagnostic]) raises:
    """Asserts that the function with these lines is rejected with exactly
    the diagnostics `want`, one for each rule it breaks."""
    var text = func(lines)
    var ds = diagnostics(text)
    assert_true(
        ds == want,
        String("got:\n", shown(ds), "want:\n", shown(want), "\n", text),
    )


def any_holds(ds: List[Diagnostic], needle: String) -> Bool:
    """Whether a diagnostic of `ds` holds `needle`."""
    for d in ds:
        if needle in d.message:
            return True
    return False


def test_the_dead_block_of_the_spec_is_rejected_and_named() raises:
    var text = (
        "func @f() -> i32 {\n^entry:\n  %c: i32 = const 0 @0\n  ret %c"
        " @0\n^dead:\n  %d: i32 = const 1 @0\n  ret %d @0\n}\n\nlocs {\n  @0 ="
        " unknown\n}\n"
    )
    var ds = diagnostics(text)
    assert_equal(len(ds), 1, shown(ds))
    ref d = ds[0]
    assert_true("^dead" in d.message, String(d))
    assert_true(
        d.func == Optional(String("f"))
        and d.block == Optional(String("dead"))
        and d.loc == Optional(LocRef(0)),
        String(d),
    )


def test_a_function_needs_an_entry_block_without_arguments() raises:
    _ = rejects(one_func("func @f() {\n}\n"), "has no entry block")
    _ = rejects(func(["^entry(%x: i32):", "  ret %x @0"]), "declares arguments")


def test_labels_are_unique() raises:
    var ds = rejects(
        func(["^entry:", "  ret %a @0", "^entry:", "  ret %a @0"]),
        "names more than one block",
    )
    for d in ds:
        assert_true(d.block == Optional(String("entry")), shown(ds))


def test_every_stated_type_is_valid() raises:
    _ = rejects(
        one_func("func @f(%x: i0) {\n^e:\n  ret @0\n}\n"),
        "the type of %x, i0, is not valid",
    )
    _ = rejects(
        one_func(
            "func @f() -> i0 {\n^e:\n  %c: i0 = const 0 @0\n  ret %c @0\n}\n"
        ),
        "a result type",
    )
    _ = rejects(
        one_func(
            "func @f() -> i0 {\n^e:\n  %c: i0 = const 0 @0\n  ret %c @0\n}\n"
        ),
        "%c, i0",
    )
    _ = rejects(
        one_func("func @f(%p: ptr(1)) {\n^e:\n  ret @0\n}\n"),
        "a type names memory 1, which the data layout does not declare",
    )
    _ = rejects(
        one_func("func @f(%p: ptr) -> ptr(2) {\n^e:\n  ret %p @0\n}\n"),
        "a type names memory 2, which the data layout does not declare",
    )


def test_the_default_memory_has_pointers() raises:
    var text = one_func(
        "func @f(%p: ptr) -> ptr {\n^e:\n  br ^b(%p) @0\n^b(%q: ptr):\n  ret %q"
        " @0\n}\n"
    )
    var ds = diagnostics(text)
    assert_equal(len(ds), 0, shown(ds))


def test_every_block_holds_an_op() raises:
    _ = rejects(func(["^entry:"]), "block ^entry holds no ops")


def test_a_core_op_owns_no_region() raises:
    _ = rejects(
        func(["^entry:", "  ret %a {", "  } @0"]),
        "the regions of ret are not of the kinds that its registration states",
    )
    _ = rejects(
        func(["^entry:", "  ret %a { toy.graph", "  } @0"]),
        "is of kind toy.graph, which no dialect registers",
    )
    var text = func(
        [
            "^entry:",
            "  ret %v {",
            "  ^r:",
            "    %v: i32 = const 1 @0",
            "    ret %v @0",
            "  } @0",
        ]
    )
    _ = rejects(text, "%v is defined inside a region, and is not in scope here")


def test_the_terminator_is_the_last_op_and_only_the_last() raises:
    var ds = rejects(
        func(["^entry:", "  ret %a @0", "  %c: i32 = const 1 @0"]),
        "is not the last op of ^entry",
    )
    var found = False
    for d in ds:
        if "does not end with a terminator" in d.message and d.op == Optional(
            1
        ):
            found = True
    assert_true(found, shown(ds))
    _ = rejects(
        func(["^entry:", "  %c: i32 = const 1 @0"]),
        "does not end with a terminator",
    )


def count(n: Int) -> String:
    """The message about a `const` with `n` successors."""
    return String("const has ", n, " successors, and its registration says 0")


def test_only_terminators_have_successors_and_as_many_as_registered() raises:
    """The successor count and the terminator rule are two rules of
    `OpValid`: an op that is not a terminator and has successors breaks
    both (#59)."""
    var only = "const is not a terminator, and only terminators have successors"
    rejected(
        [
            "^entry:",
            "  %c: i32 = const 1 ^b @0",
            "  ret %a @0",
            "^b:",
            "  ret %a @0",
        ],
        [at_op("entry", 0, count(1)), at_op("entry", 0, only)],
    )
    rejected(
        [
            "^entry:",
            "  %c: i32 = const 1 ^b, ^b @0",
            "  ret %a @0",
            "^b:",
            "  ret %a @0",
        ],
        [at_op("entry", 0, count(2)), at_op("entry", 0, only)],
    )
    rejected(
        ["^entry:", "  %c: i32 = const 1 ^b @0", "^b:", "  ret %a @0"],
        [
            at_op("entry", 0, "block ^entry does not end with a terminator"),
            at_op("entry", 0, count(1)),
            at_op("entry", 0, only),
        ],
    )
    rejected(
        ["^entry:", "  ret %a, ^b @0", "^b:", "  ret %a @0"],
        [
            at_op(
                "entry", 0, "ret has 1 successors, and its registration says 0"
            )
        ],
    )


def at(message: String) -> Diagnostic:
    """A diagnostic about the op at index 0 of `^entry`."""
    return at_op("entry", 0, message)


comptime RET = "ret has 1 successors, and its registration says 0"


def test_successors_name_blocks_other_than_the_entry_and_pass_their_arguments() raises:
    rejected(
        ["^entry:", "  ret %a, ^entry @0"],
        [at("no branch may go to the entry block ^entry"), at(RET)],
    )
    rejected(
        ["^entry:", "  ret %a, ^entry(%a) @0"],
        [
            at("no branch may go to the entry block ^entry"),
            at("successor ^entry passes (i32) but the block takes ()"),
            at(RET),
        ],
    )
    rejected(
        ["^entry:", "  ret %a, ^nowhere @0"],
        [at("successor ^nowhere is not a block of the function"), at(RET)],
    )
    rejected(
        ["^entry:", "  ret %a, ^b(%a) @0", "^b(%x: i64):", "  ret %a @0"],
        [at("successor ^b passes (i32) but the block takes (i64)"), at(RET)],
    )
    rejected(
        ["^entry:", "  ret %a, ^b @0", "^b(%x: i64):", "  ret %a @0"],
        [at("successor ^b passes () but the block takes (i64)"), at(RET)],
    )


def test_an_undefined_successor_argument_breaks_scope_and_the_successor_rule() raises:
    """A successor argument that is not defined breaks two rules of
    `OpValid`: the use is not in scope, and the successor does not pass a
    value of the right type for each argument of its block (`SuccValid`)
    (#59)."""
    var undefined = (
        "successor argument %undefined is not defined in the function"
    )
    rejected(
        [
            "^entry:",
            "  ret %a, ^b(%undefined) @0",
            "^b(%x: i64):",
            "  ret %a @0",
        ],
        [
            at(undefined),
            at("successor ^b passes (%undefined) but the block takes (i64)"),
            at(RET),
        ],
    )
    rejected(
        [
            "^entry:",
            "  ret %a, ^b(%a, %undefined) @0",
            "^b(%x: i32, %y: i32):",
            "  ret %a @0",
        ],
        [
            at(undefined),
            at(
                "successor ^b passes (i32, %undefined) but the block takes"
                " (i32, i32)"
            ),
            at(RET),
        ],
    )
    rejected(
        ["^entry:", "  ret %a, ^b(%undefined) @0", "^b:", "  ret %a @0"],
        [
            at(undefined),
            at("successor ^b passes (%undefined) but the block takes ()"),
            at(RET),
        ],
    )
    rejected(
        ["^entry:", "  ret %a, ^nowhere(%undefined) @0"],
        [
            at(undefined),
            at("successor ^nowhere is not a block of the function"),
            at(RET),
        ],
    )
    rejected(
        [
            "^entry:",
            "  %c: i32 = const 1 ^b(%undefined) @0",
            "  ret %a @0",
            "^b(%x: i32):",
            "  ret %a @0",
        ],
        [
            at(undefined),
            at("successor ^b passes (%undefined) but the block takes (i32)"),
            at("const has 1 successors, and its registration says 0"),
            at(
                "const is not a terminator, and only terminators have"
                " successors"
            ),
        ],
    )


def test_a_use_comes_after_its_definition() raises:
    var text = func(
        [
            "^entry:",
            "  %b: i32 = add %c, %a @0",
            "  %c: i32 = const 1 @0",
            "  ret %b @0",
        ]
    )
    var ds = rejects(text, "%c is used before it is defined")
    assert_true(ds[0].op == Optional(0), shown(ds))
    _ = rejects(
        func(["^entry:", "  %b: i32 = add %b, %a @0", "  ret %b @0"]),
        "%b is used before",
    )


def test_ret_returns_the_function_result_types() raises:
    _ = rejects(
        one_func("func @f(%a: i32) -> i64 {\n^e:\n  ret %a @0\n}\n"),
        "ret returns (i32) but the function returns (i64)",
    )
    _ = rejects(
        one_func("func @f(%a: i32) {\n^e:\n  ret %a @0\n}\n"),
        "returns (i32) but the function returns ()",
    )
    _ = rejects(
        one_func("func @f(%a: i32) -> i32, i32 {\n^e:\n  ret %a @0\n}\n"),
        "returns (i32, i32)",
    )


def test_every_location_reference_is_in_the_table() raises:
    var ds = rejects(
        func(["^entry:", "  ret %a @7"]),
        "location reference @7 is not in the location table",
    )
    assert_true(ds[0].loc == Optional(LocRef(7)), shown(ds))


def test_symbols_are_unique() raises:
    var f = "func @f() {\n^e:\n  ret @0\n}\n\n"
    _ = rejects(
        one_func(String(f, f)), "the symbol @f names more than one item"
    )
    var q = 'func @"a b"() {\n^e:\n  ret @0\n}\n\n'
    _ = rejects(one_func(String(q, q)), '@"a b" names more than one item')


def table(entries: String) -> String:
    """A module of the location table with these entries alone."""
    return String("locs {\n", entries, "}\n")


def test_the_location_table_is_valid() raises:
    var entries: List[String] = [
        "  @1 = unknown\n  @0 = unknown\n",
        "  @0 = unknown\n  @0 = unknown\n",
        '  @0 = "f":0:1 to 1:1\n',
        '  @0 = "f":2:1 to 1:1\n',
        '  @0 = "f":2:5 to 2:4\n',
        "  @0 = fused()\n",
        "  @0 = unknown\n  @1 = fused(@0)\n",
        "  @0 = derived(@0)\n",
        "  @0 = derived(@1)\n  @1 = unknown\n",
        "  @0 = callsite(@0 at @9)\n",
        "  @1 = unknown\n  @3 = fused(@1, @2)\n",
    ]
    var needles: List[String] = [
        "@0 comes after @1",
        "@0 comes after @0",
        "starts at line 1 or later",
        "does not end before it starts",
        "does not end before it starts",
        "fuses at least two",
        "fuses at least two",
        "@0 refers to @0, which does not come before it",
        "@0 refers to @1, which does not come before it",
        "@0 refers to @9, which the table does not hold",
        "@3 refers to @2, which the table does not hold",
    ]
    for i in range(len(entries)):
        var ds = rejects(table(entries[i]), needles[i])
        for d in ds:
            assert_true(not d.func and not d.loc, shown(ds))
    var oks: List[String] = [
        '  @0 = "f":2:5 to 2:0\n',
        '  @0 = "f":2:0 to 2:4\n',
        '  @0 = "f":2:9 to 3:1\n',
    ]
    for ok in oks:
        assert_equal(len(diagnostics(table(ok))), 0, ok)


def test_every_broken_rule_is_reported() raises:
    var text = (
        "func @f() -> i64 {\n^entry(%x: i0):\n  ret %x @3\n^dead:\n}\n\nfunc"
        " @f() {\n}\n\nlocs {\n  @1 = unknown\n  @0 = unknown\n}\n"
    )
    var ds = diagnostics(text)
    var needles: List[String] = [
        "@0 comes after @1",
        "the symbol @f names more than one item",
        "declares arguments",
        "%x, i0, is not valid",
        "block ^dead is not reachable",
        "block ^dead holds no ops",
        "@3 is not in the location table",
        "ret returns (i0) but the function returns (i64)",
        "has no entry block",
    ]
    for needle in needles:
        assert_true(any_holds(ds, needle), String(needle, ": ", shown(ds)))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
