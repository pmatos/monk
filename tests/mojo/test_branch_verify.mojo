"""The rules of the control-flow graph on `br` and `cond_br` (pmatos/funk#19):
`Func.Valid`, `Func.OpValid` and `Func.SuccValid` in
`lean/Koan/Validation/Rules.lean`, with dominance as
`lean/Koan/Validation/Dominance.lean` defines it. Each broken rule is a
validation error that names the function, the block, the op's index and
its location reference; a rule about a block names the block, at the
location of its first op. The port of funk's
`crates/funk-ir/tests/branch_verify.rs`."""

from std.testing import assert_true, TestSuite

from monk_ir.ir.location import LocRef
from monk_ir.verify.diagnostic import Diagnostic
from common import diagnostics
from diag_checks import assert_diagnostics, shown


def func(body: String) -> String:
    """A module of `@f(%n: i32, %c: i1) -> i32` with this body. Its location
    table has `@0` to `@9`, so each op can have a reference of its own."""
    var locs = String()
    for k in range(10):
        locs += String("  @", k, " = unknown\n")
    return String(
        "func @f(%n: i32, %c: i1) -> i32 {\n",
        body,
        "}\n\nlocs {\n",
        locs,
        "}\n",
    )


def at_op(
    block: String, index: Int, loc: UInt32, message: String
) -> Diagnostic:
    """A diagnostic about the op at `index` of block `block` of `@f`, at `@loc`.
    """
    return Diagnostic(
        message,
        Optional(String("f")),
        Optional(block),
        Optional(index),
        Optional(LocRef(loc)),
    )


def at_block(block: String, loc: UInt32, message: String) -> Diagnostic:
    """A diagnostic about block `block` of `@f`, whose first op is at `@loc`."""
    var d = at_op(block, 0, loc, message)
    d.op = None
    return d^


def rejected(body: String, want: List[Diagnostic]) raises:
    """Asserts that `body` is rejected with exactly the diagnostics `want`."""
    var text = func(body)
    assert_diagnostics(diagnostics(text), want, String("\n", text))


def test_a_loop_with_block_arguments_is_valid() raises:
    rejected(
        String(
            "^entry:\n",
            "  %zero: i32 = const 0 @0\n",
            "  br ^loop(%n, %zero) @1\n",
            "^loop(%i: i32, %acc: i32):\n",
            "  %one: i32 = const 1 @2\n",
            "  %acc1: i32 = add %acc, %i @2\n",
            "  %i1: i32 = sub %i, %one @2\n",
            "  cond_br %c, ^loop(%i1, %acc1), ^exit(%acc1) @3\n",
            "^exit(%r: i32):\n",
            "  ret %r @4\n",
        ),
        List[Diagnostic](),
    )


def diamond(join: String, right: String) -> String:
    """A diamond: `^entry` goes to `^left`, which defines `%x`, or to
    `^right`, whose op is `right`; both go to `^join`, whose op is `join`."""
    return String(
        (
            "^entry:\n  cond_br %c, ^left, ^right @0\n^left:\n  %x: i32 = const"
            " 1 @1\n  "
        ),
        "br ^join(%x) @2\n^right:\n  ",
        right,
        " @3\n^join(%j: i32):\n  ",
        join,
        " @4\n",
    )


def test_a_use_must_be_dominated_by_its_definition() raises:
    var x = "%x is defined in ^left, which does not dominate ^join"
    rejected(diamond("ret %x", "br ^join(%n)"), [at_op("join", 0, 4, x)])
    x = "%x is defined in ^left, which does not dominate ^right"
    rejected(diamond("ret %j", "br ^join(%x)"), [at_op("right", 0, 3, x)])
    var arg = "%l is an argument of ^left, which does not dominate ^right"
    rejected(
        String(
            (
                "^entry:\n  cond_br %c, ^left(%n), ^right @0\n^left(%l: i32):\n"
                "  br ^right @1\n"
            ),
            "^right:\n  ret %l @2\n",
        ),
        [at_op("right", 0, 2, arg)],
    )
    var back = "%i1 is defined in ^body, which does not dominate ^loop"
    rejected(
        String(
            (
                "^entry:\n  br ^loop(%n) @0\n^loop(%i: i32):\n  %k: i32 = add"
                " %i, %i1 @1\n  "
            ),
            (
                "cond_br %c, ^body, ^exit @2\n^body:\n  %i1: i32 = add %i, %n"
                " @3\n  br ^loop(%i1) @4\n"
            ),
            "^exit:\n  ret %i @5\n",
        ),
        [at_op("loop", 0, 1, back)],
    )
    rejected(
        "^entry:\n  br ^b @0\n^b:\n  br ^c(%y) @1\n^c(%y: i32):\n  ret %y @2\n",
        [
            at_op(
                "b",
                0,
                1,
                "%y is an argument of ^c, which does not dominate ^b",
            )
        ],
    )
    var before = "%y is used before it is defined"
    rejected(
        String(
            (
                "^entry:\n  br ^b @0\n^b:\n  %x: i32 = add %y, %n @1\n  %y: i32"
                " = const 2 @2\n  "
            ),
            "ret %x @3\n",
        ),
        [at_op("b", 0, 1, before)],
    )


def wrong(op: String) -> String:
    """A body whose entry block ends with `op`, and whose block `^b` takes
    one `i32`."""
    return String("^entry:\n  ", op, " @0\n^b(%x: i32):\n  ret %x @5\n")


def test_a_successor_passes_one_value_of_the_right_type_per_argument() raises:
    rejected(
        wrong("br ^b"),
        [
            at_op(
                "entry",
                0,
                0,
                "successor ^b passes () but the block takes (i32)",
            )
        ],
    )
    rejected(
        wrong("br ^b(%n, %n)"),
        [
            at_op(
                "entry",
                0,
                0,
                "successor ^b passes (i32, i32) but the block takes (i32)",
            )
        ],
    )
    rejected(
        wrong("br ^b(%c)"),
        [
            at_op(
                "entry",
                0,
                0,
                "successor ^b passes (i1) but the block takes (i32)",
            )
        ],
    )
    rejected(
        wrong("cond_br %c, ^b(%n), ^b(%c)"),
        [
            at_op(
                "entry",
                0,
                0,
                "successor ^b passes (i1) but the block takes (i32)",
            )
        ],
    )
    rejected(
        wrong("cond_br %c, ^b, ^b(%n)"),
        [
            at_op(
                "entry",
                0,
                0,
                "successor ^b passes () but the block takes (i32)",
            )
        ],
    )


def test_every_block_ends_in_exactly_one_terminator() raises:
    rejected(
        "^entry:\n  br ^b @0\n^b:\n  %x: i32 = const 1 @1\n",
        [at_op("b", 0, 1, "block ^b does not end with a terminator")],
    )
    rejected(
        "^entry:\n  br ^b @0\n  %x: i32 = const 1 @1\n^b:\n  ret %n @2\n",
        [
            at_op(
                "entry",
                0,
                0,
                "br ends a block, and is not the last op of ^entry",
            ),
            at_op("entry", 1, 1, "block ^entry does not end with a terminator"),
        ],
    )
    rejected(
        "^entry:\n  cond_br %c, ^b, ^b @0\n  br ^b @1\n^b:\n  ret %n @2\n",
        [
            at_op(
                "entry",
                0,
                0,
                "cond_br ends a block, and is not the last op of ^entry",
            )
        ],
    )


comptime BLOCKS = "^a:\n  br ^b @1\n^b:\n  ret %n @2\n"
"""Two blocks after the entry: `^a` goes to `^b`, which returns."""


def count(op: String, n: Int, want: Int) raises:
    """Asserts that the entry block's branch `op`, which has `n`
    successors, is rejected because its registration says `want`."""
    var name = String(op.split(" ")[0])
    rejected(
        String("^entry:\n  ", op, " @0\n", BLOCKS),
        [
            at_op(
                "entry",
                0,
                0,
                String(
                    name,
                    " has ",
                    n,
                    " successors, and its registration says ",
                    want,
                ),
            )
        ],
    )


def test_each_branch_has_as_many_successors_as_its_op() raises:
    count("br ^a, ^b", 2, 1)
    count("cond_br %c, ^a", 1, 2)
    count("cond_br %c, ^a, ^b, ^a", 3, 2)
    # With no successor at all, ^a and ^b are unreachable too.
    var ds = diagnostics(func(String("^entry:\n  br @0\n", BLOCKS)))
    var none = at_op(
        "entry", 0, 0, "br has 0 successors, and its registration says 1"
    )
    var found = False
    for d in ds:
        if d == none:
            found = True
    assert_true(found, shown(ds))


def test_a_branch_names_a_block_of_the_function() raises:
    var unknown = "successor ^nowhere is not a block of the function"
    rejected("^entry:\n  br ^nowhere @0\n", [at_op("entry", 0, 0, unknown)])
    rejected(
        (
            "^entry:\n  cond_br %c, ^b(%n), ^nowhere(%n) @0\n^b(%x: i32):\n "
            " ret %x @1\n"
        ),
        [at_op("entry", 0, 0, unknown)],
    )


def not_reachable(b: String) -> String:
    """Why the block `^b` is rejected: the entry does not reach it."""
    return String("block ^", b, " is not reachable from the entry")


def test_every_block_is_reachable_from_the_entry() raises:
    rejected(
        "^entry:\n  ret %n @0\n^dead:\n  %d: i32 = const 1 @1\n  ret %d @1\n",
        [at_block("dead", 1, not_reachable("dead"))],
    )
    # Blocks that branch to each other, or to themselves, but that the entry
    # does not reach, are unreachable all the same.
    rejected(
        String(
            (
                "^entry:\n  ret %n @0\n^a:\n  br ^b @1\n^b:\n  cond_br %c, ^a,"
                " ^b @2\n^self:\n  "
            ),
            "br ^self @3\n",
        ),
        [
            at_block("a", 1, not_reachable("a")),
            at_block("b", 2, not_reachable("b")),
            at_block("self", 3, not_reachable("self")),
        ],
    )
    # An unreachable block that branches into the reachable ones does not
    # make them unreachable.
    rejected(
        "^entry:\n  br ^b @0\n^b:\n  ret %n @1\n^island:\n  br ^b @2\n",
        [at_block("island", 2, not_reachable("island"))],
    )


def test_no_branch_goes_to_the_entry_block() raises:
    var entry = "no branch may go to the entry block ^entry"
    rejected(
        "^entry:\n  br ^b @0\n^b:\n  br ^entry @1\n", [at_op("b", 0, 1, entry)]
    )
    rejected(
        "^entry:\n  cond_br %c, ^b, ^entry @0\n^b:\n  ret %n @1\n",
        [at_op("entry", 0, 0, entry)],
    )


def test_a_successor_passes_only_values_the_function_defines() raises:
    rejected(
        "^entry:\n  br ^b(%undefined) @0\n^b(%x: i32):\n  ret %x @1\n",
        [
            at_op(
                "entry",
                0,
                0,
                "successor argument %undefined is not defined in the function",
            ),
            at_op(
                "entry",
                0,
                0,
                "successor ^b passes (%undefined) but the block takes (i32)",
            ),
        ],
    )
    rejected(
        (
            "^entry:\n  cond_br %c, ^b(%n), ^b(%undefined) @0\n^b(%x: i32):\n "
            " ret %x @1\n"
        ),
        [
            at_op(
                "entry",
                0,
                0,
                "successor argument %undefined is not defined in the function",
            ),
            at_op(
                "entry",
                0,
                0,
                "successor ^b passes (%undefined) but the block takes (i32)",
            ),
        ],
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
