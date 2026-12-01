"""`monk` on a standard input, output or error that was closed when it
started (ADR-2026-11-09-1603): monk opens `/dev/null` on each one before it
runs, as Rust's standard library does for funk, so monk behaves as it does
on `/dev/null`. The port of funk's `crates/funk/tests/closed_fds.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_run import DEAD, SEVEN, Ran, dir, file, replace_first, run_sh


def monk_with(redirect: String, args: List[String]) raises -> Ran:
    """Runs monk with `args` from a shell that applies `redirect` first,
    such as `<&-`, which closes standard input."""
    return run_sh(String('exec "$0" "$@" ', redirect), args)


def test_a_closed_descriptor_that_monk_does_not_use_is_no_error() raises:
    var seven = file("closed-unused.koan", SEVEN)
    var run = monk_with(">&-", ["verify", seven])
    assert_equal(run.status, 0, run.stderr)
    assert_equal(run.stderr, "")
    run = monk_with("<&-", ["verify", "--json", seven])
    assert_equal(run.status, 0, run.stderr)
    assert_true('"verdict":"accepted"' in run.stdout)


def direct(null: String, args: List[String]) raises -> Ran:
    """Runs monk with `args` and the stream that `null` redirects, such as
    `</dev/null`, on `/dev/null`, as Rust's `Stdio::null` gives it."""
    return run_sh(String('exec "$0" "$@" ', null), args)


def test_closed_descriptors_behave_as_on_dev_null() raises:
    """`<>` opens `/dev/null` for reading and writing, as Python's
    `subprocess.DEVNULL` and the standard library's own reopening of a
    closed descriptor do."""
    var seven = file("dev-null.koan", SEVEN)
    var nc = file("dev-null-nc.koan", replace_first(SEVEN, "  %c", "    %c"))
    var bad = file("dev-null-bad.koan", "func @f(\n")
    var dead = file("dev-null-dead.koan", DEAD)
    var out = String(dir("dev-null"), "/seven")
    var parse_error = '{"file":"-","verdict":"parse-error"'
    var reading: List[List[String]] = [
        ["verify", "--json", "-"],
        ["fmt", "--json", "-"],
        ["build", "--json", "-o", out, "-"],
    ]
    for args in reading:
        var label = String(" ").join(args)
        var run = direct("</dev/null", args)
        assert_equal(run.status, 1, label)
        assert_true(run.stdout.startswith(parse_error), label)
        for redirect in ["<&-", "</dev/null", "<>/dev/null"]:
            run = monk_with(redirect, args)
            assert_equal(run.status, 1, String(redirect, " ", label))
            assert_true(
                run.stdout.startswith(parse_error), String(redirect, " ", label)
            )
    var writing: List[List[String]] = [
        ["--version"],
        ["verify", "--json", seven],
        ["fmt", seven],
        ["fmt", "--json", seven],
        ["fmt", "--check", nc],
        ["build", "--json", "-o", out, seven],
    ]
    var statuses: List[Int] = [0, 0, 0, 0, 1, 0]
    for i in range(len(writing)):
        var label = String(" ").join(writing[i])
        var run = direct(">/dev/null", writing[i])
        assert_equal(run.status, statuses[i], label)
        assert_equal(run.stderr, "", label)
        for redirect in [">&-", ">/dev/null", "1<>/dev/null"]:
            run = monk_with(redirect, writing[i])
            assert_equal(run.status, statuses[i], String(redirect, " ", label))
            assert_equal(run.stderr, "", String(redirect, " ", label))
    var failing: List[List[String]] = [
        ["fmt", bad],
        ["verify", bad],
        ["verify", dead],
        ["build", "-o", out, dead],
    ]
    for args in failing:
        var label = String(" ").join(args)
        var run = direct("2>/dev/null", args)
        assert_equal(run.status, 1, label)
        for redirect in ["2>&-", "2>/dev/null", "2<>/dev/null"]:
            run = monk_with(redirect, args)
            assert_equal(run.status, 1, String(redirect, " ", label))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
