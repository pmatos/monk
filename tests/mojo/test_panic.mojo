"""A panic ends monk with exit status 2, as the `catch_unwind` in funk's
`main` gives it, and not by a signal (#28). No input makes monk panic, so
the test builds panic_probe.mojo, which sets the same handling as monk's
`main` and then panics."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_run import dir, quote, read_text, shell
from monk_sys.libc import run_shell
from monk_sys.panic import from_src


@fieldwise_init
struct Ended(Movable):
    """How the probe ended: its exit status and what it wrote."""

    var status: Int
    var stdout: String
    var stderr: String


def probe(mode: String) raises -> Ended:
    """Builds the probe and runs it so that it panics as `mode` says."""
    var d = dir(String("panic-", mode))
    var exe = String(d, "/probe")
    shell(
        String(
            "uv run --locked --group mojo mojo build --Werror -I src -o ",
            quote(exe),
            " tests/mojo/panic_probe.mojo",
        )
    )
    var out_path = String(d, "/stdout")
    var err_path = String(d, "/stderr")
    var status = run_shell(
        String(
            quote(exe),
            " ",
            quote(mode),
            " >",
            quote(out_path),
            " 2>",
            quote(err_path),
        )
    )
    return Ended(status, read_text(out_path), read_text(err_path))


def test_a_panic_reports_on_standard_error_and_exits_with_2() raises:
    var ended = probe("panic")
    assert_equal(ended.status, 2)
    assert_equal(ended.stdout, "")
    assert_true(
        ended.stderr.startswith("thread 'main' panicked at ")
        and "panic_probe.mojo:" in ended.stderr
        and ended.stderr.endswith(":\na bug\n"),
        ended.stderr,
    )


def test_a_panic_without_the_handling_ends_by_sigabrt() raises:
    var ended = probe("bare")
    assert_equal(ended.status, 128 + 6)
    assert_true(":\na bug\n" in ended.stderr, ended.stderr)


def test_a_failed_check_of_the_runtime_reports_on_standard_error() raises:
    # Mojo writes the message to descriptor 1, which monk's `main` points
    # at standard error, as funk reported a panic there (#37).
    var ended = probe("value")
    assert_equal(ended.status, 2)
    assert_equal(ended.stdout, "before the check\n")
    assert_true(
        ended.stderr.startswith("ABORT: ")
        and "empty `Optional`" in ended.stderr,
        ended.stderr,
    )


def test_the_place_of_a_panic_is_named_from_src() raises:
    assert_equal(
        from_src("/home/a/monk/src/monk_ir/ir/x.mojo"), "src/monk_ir/ir/x.mojo"
    )
    assert_equal(from_src("/a/src/b/src/c.mojo"), "src/c.mojo")
    assert_equal(from_src("/a/tests/t.mojo"), "/a/tests/t.mojo")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
