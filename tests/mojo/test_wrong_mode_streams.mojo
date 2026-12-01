"""`monk` on a standard stream open in the wrong mode
(`docs/decisions/rust-ir-and-tools-monk.md#standard-streams`): a standard
input open only for writing, or a standard output or error open only for
reading. Every read or write on such a descriptor fails with `EBADF`, and
monk reports it as `koan-ref` does. The port of funk's
`crates/funk/tests/wrong_mode_streams.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_run import (
    SEVEN,
    Ran,
    check_unwritable_stderr,
    dir,
    file,
    quote,
    read_text,
    replace_first,
    run_sh,
    write_file,
)


def monk_with(redirect: String, path: String, args: List[String]) raises -> Ran:
    """Runs monk with `args` from a shell that applies `redirect` first,
    with `$STREAM` set to `path`, such as `1<"$STREAM"`, which opens
    standard output on `path` for reading only."""
    var script = String(
        "STREAM=", quote(path), '; export STREAM; exec "$0" "$@" ', redirect
    )
    return run_sh(script, args)


def test_a_standard_input_open_only_for_writing_is_an_io_error() raises:
    var tmp = dir("write-only-stdin")
    var sink = String(tmp, "/sink")
    write_file(sink, "")
    var out = String(tmp, "/seven")
    var json_runs: List[List[String]] = [
        ["verify", "--json", "-"],
        ["fmt", "--json", "-"],
        ["fmt", "--check", "--json", "-"],
        ["build", "--json", "-o", out, "-"],
    ]
    var io_error = String(
        '{"file":"-","verdict":"io-error","diagnostics":',
        '[{"kind":"io-error","message":"cannot read standard input: ',
    )
    for args in json_runs:
        var label = String(" ").join(args)
        var run = monk_with('0>>"$STREAM"', sink, args)
        assert_equal(run.status, 2, label)
        assert_true(
            run.stdout.startswith(io_error), String(label, ": ", run.stdout)
        )
    var text_runs: List[List[String]] = [
        ["verify", "-"],
        ["fmt", "-"],
        ["fmt", "--check", "-"],
        ["build", "-o", out, "-"],
    ]
    for args in text_runs:
        var label = String(" ").join(args)
        var run = monk_with('0>>"$STREAM"', sink, args)
        assert_equal(run.status, 2, label)
        assert_true(
            run.stderr.startswith("-: error: cannot read standard input: "),
            String(label, ": ", run.stderr),
        )
    assert_equal(read_text(sink), "")


def test_a_standard_output_open_only_for_reading_is_a_failed_write() raises:
    var seven = file("read-only-stdout.koan", SEVEN)
    var nc = file(
        "read-only-stdout-nc.koan", replace_first(SEVEN, "  %c", "    %c")
    )
    var out = String(dir("read-only-stdout"), "/seven")
    var runs: List[List[String]] = [
        ["--help"],
        ["help"],
        ["--version"],
        ["verify", "--json", seven],
        ["fmt", seven],
        ["fmt", "--check", nc],
        ["fmt", "--json", seven],
        ["build", "--json", "-o", out, seven],
    ]
    for args in runs:
        var label = String(" ").join(args)
        var run = monk_with('1<"$STREAM"', seven, args)
        assert_equal(run.status, 2, label)
        assert_true(
            run.stderr.startswith("monk: cannot write standard output: "),
            String(label, ": ", run.stderr),
        )
        assert_false("panicked" in run.stderr, run.stderr)


def test_a_run_that_writes_nothing_to_an_unwritable_standard_output_exits_as_before() raises:
    var seven = file("read-only-stdout-unused.koan", SEVEN)
    var out = String(dir("read-only-stdout-unused"), "/seven")
    var runs: List[List[String]] = [
        ["verify", seven],
        ["fmt", "--check", seven],
        ["build", "-o", out, seven],
    ]
    for args in runs:
        var label = String(" ").join(args)
        var run = monk_with('1<"$STREAM"', seven, args)
        assert_equal(run.status, 0, label)
        assert_equal(run.stderr, "", label)


def test_a_standard_error_open_only_for_reading_fails_each_diagnostic() raises:
    var seven = file("read-only-stderr.koan", SEVEN)

    def read_only_stderr(args: List[String]) raises {imm seven} -> Ran:
        return monk_with('2<"$STREAM"', seven, args)

    check_unwritable_stderr("read-only-stderr", read_only_stderr)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
