"""`monk fmt --check` needs memory linear in its input, not in the
canonical text (pmatos/funk#51): the canonical text of nested regions grows
with the square of their depth (`docs/decisions/rust-ir-and-tools.md#nesting`),
so a small file that is not canonical can have a canonical text far larger
than any memory budget, and it still gets its verdict
(`docs/decisions/rust-ir-and-tools-monk.md#monk-fmt`). The port of funk's
`crates/funk/tests/fmt_check_memory.rs`.

funk's test also limits the address space, with `ulimit -v`, to 16 MiB
above the budget. A Mojo executable cannot start under that limit: its
allocator, tcmalloc, reserves address space in aligned blocks of 1 GiB, and
monk aborts at start-up below about 4 GiB of address space. So the run here
is limited by its data alone, `ulimit -d`, which counts every page that
the allocator hands out: a Mojo program that allocates 300 MiB dies under
it.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module

from monk_run import Ran, file, run_sh, shell

comptime DEPTH = 20_000
"""Levels of nested regions in the test's file."""

comptime BUDGET_KIB = 256 * 1024
"""The memory the run may use for data, in KiB: 256 MiB."""


def nested(d: Int) -> String:
    """A module whose function nests `d` regions, each `ret` holding the
    next, with no indentation, so it is not canonical from its third line
    on."""
    return String(
        "func @f() {\n^e:\n",
        "ret {\n^e:\n" * d,
        "ret @0\n",
        "} @0\n" * d,
        "}\n\nlocs {\n  @0 = unknown\n}\n",
    )


def canonical_len(d: Int) -> Int:
    """The size of the canonical text of `nested(d)`: level `k` from 0 adds
    three lines indented `2 + 4k` or `4 + 4k` spaces."""
    return 6 * d * d + 21 * d + 52


def monk_on_budget(args: List[String]) raises -> Ran:
    """Runs monk with `args` and its data limited to the budget."""
    return run_sh(String("ulimit -d ", BUDGET_KIB, ' && exec "$0" "$@"'), args)


def test_canonical_len_is_the_size_of_the_printed_text() raises:
    var reg = core_registry()
    for d in range(40):
        var m = parse(nested(d), reg)
        assert_equal(
            print_module(m).byte_length(), canonical_len(d), String("depth ", d)
        )


def test_check_gives_a_verdict_when_the_canonical_text_exceeds_the_budget() raises:
    var input = nested(DEPTH)
    assert_true(input.byte_length() < 400_000, String(input.byte_length()))
    assert_true(canonical_len(DEPTH) > 8 * BUDGET_KIB * 1024)
    var path = file("fmt-check-memory.koan", input)
    try:
        var out = monk_on_budget(["fmt", "--check", path])
        assert_equal(out.status, 1, out.stderr)
        assert_equal(out.stdout, String(path, "\n"))
        assert_equal(out.stderr, "")

        out = monk_on_budget(["fmt", "--check", "--json", path])
        assert_equal(out.status, 1, out.stderr)
        var json = out.stdout
        assert_true('"verdict":"accepted"' in json, json)
        assert_true(json.endswith('"canonical":false}\n'), json)
    finally:
        shell(String("rm -f '", path, "'"))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
