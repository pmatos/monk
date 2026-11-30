"""Tests of monk.cli: each request and each usage error of funk's driver."""

from std.testing import assert_equal, assert_true, TestSuite

from monk.cli import Request, parse_args


def outcome(args: List[String]) -> String:
    """The request of `args`, as a short string to compare."""
    match parse_args(args):
        case .help():
            return "help"
        case .version():
            return "version"
        case .run(a):
            var s = String("run ", a.command)
            for f in a.files:
                s += " " + f
            return s
        case .usage(why):
            return String("usage: ", why)


def test_help_and_version() raises:
    assert_equal(outcome(["--help"]), "help")
    assert_equal(outcome(["fmt", "-h", "x"]), "help")
    assert_equal(outcome(["help"]), "help")
    assert_equal(outcome(["-V"]), "version")
    assert_equal(outcome(["verify", "--version"]), "version")


def test_flags_stop_at_double_dash() raises:
    assert_equal(outcome(["fmt", "--", "--help"]), "run fmt --help")
    assert_equal(outcome(["build", "-o", "--help", "x"]), "run build x")


def test_usage_errors() raises:
    assert_equal(outcome([]), "usage: missing command")
    assert_equal(outcome(["frob"]), "usage: unknown command frob")
    assert_equal(
        outcome(["fmt"]), "usage: no FILE given; use - for standard input"
    )
    assert_equal(
        outcome(["fmt", "--bogus", "x"]), "usage: unknown option --bogus"
    )
    assert_equal(
        outcome(["fmt", "--check", "--write", "x"]),
        "usage: --check and --write exclude each other",
    )
    assert_equal(outcome(["fmt", "--check", "--check", "x"]), "run fmt x")
    assert_equal(
        outcome(["fmt", "--write", "-"]),
        "usage: --write cannot rewrite standard input",
    )
    assert_equal(
        outcome(["verify", "-", "-"]),
        "usage: - may be given once: standard input can be read only once",
    )
    assert_equal(outcome(["asm", "a", "b"]), "usage: asm takes one FILE")
    assert_equal(
        outcome(["build", "-o", "out", "a", "b"]), "usage: build takes one FILE"
    )
    assert_equal(
        outcome(["build", "x"]),
        "usage: build needs -o OUTPUT, the executable to write",
    )
    assert_equal(
        outcome(["build", "x", "-o"]),
        "usage: -o needs the path of the executable",
    )
    assert_equal(
        outcome(["build", "-o", "a", "-o", "b", "x"]),
        "usage: -o may be given once",
    )
    assert_equal(outcome(["verify", "-o", "x"]), "run verify -o x")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
