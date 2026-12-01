"""`monk` needs no large stack
(`docs/decisions/rust-ir-and-tools.md#nesting`): on texts nested a million
levels deep in attributes, regions and items, it gives its usual verdicts
with a main thread of 1 MiB, where a walk that recursed once per level
would overflow within a few thousand levels. The port of funk's
`crates/funk/tests/deep.rs`.
"""

from std.os import remove
from std.testing import TestSuite, assert_equal, assert_true

from monk_run import Ran, file, run_sh

comptime DEPTH = 1_000_000


def monk_on_small_stack(args: List[String]) raises -> Ran:
    """Runs monk with `args` and its stack limited to 1 MiB."""
    return run_sh('ulimit -s 1024 && exec "$0" "$@"', args)


def repeat(s: StringSpan, n: Int) -> String:
    """`s`, `n` times."""
    var text = String(capacity_bytes=s.byte_length() * n)
    for _ in range(n):
        text += s
    return text^


def parse_errors(ran: Ran, reasons: List[String]) raises:
    """Asserts that each line of a JSON report is a parse error whose
    message holds the matching reason."""
    assert_equal(ran.status, 1, ran.stderr)
    var reports = ran.stdout.splitlines()
    assert_equal(len(reports), len(reasons), ran.stdout)
    for i in range(len(reasons)):
        var report = String(reports[i])
        assert_true('"verdict":"parse-error"' in report, report)
        assert_true(reasons[i] in report, report)


def module_of(items: String) -> String:
    """A module of `items` whose table has `@0`."""
    return String(items, "\nlocs {\n  @0 = unknown\n}\n")


def test_texts_nested_a_million_levels_deep_get_their_verdicts() raises:
    var attrs = module_of(
        String(
            "func @f() ",
            repeat("h(", DEPTH),
            "x",
            repeat(")", DEPTH),
            " {\n^e:\n  ret @0\n}\n",
        )
    )
    var regions = module_of(
        String(
            "func @f() {\n^e:\n",
            repeat("toy.nest {\n^e:\n", DEPTH),
            repeat("} @0\n", DEPTH),
            "  ret @0\n}\n",
        )
    )
    var items = module_of(
        String(repeat("func @f() {\n", DEPTH), repeat("}\n", DEPTH))
    )
    # The files take tens of megabytes: they go when the test ends, passed
    # or failed.
    var paths: List[String] = [
        file("deep-attrs.koan", attrs),
        file("deep-regions.koan", regions),
        file("deep-items.koan", items),
    ]
    try:
        var reasons: List[String] = [
            "a func with no results has no attributes",
            "unknown op toy.nest",
            "holds blocks, not items",
        ]
        var args: List[String] = ["verify", "--json"]
        args.extend(paths.copy())
        parse_errors(monk_on_small_stack(args), reasons)
        var ran = monk_on_small_stack(["fmt", "--json", paths[0]])
        parse_errors(ran, [reasons[0]])
    finally:
        for path in paths:
            try:
                remove(path)
            except:
                pass


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
