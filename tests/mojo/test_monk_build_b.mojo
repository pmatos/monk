"""`monk build`: its command line, its tools and its paths
(`docs/decisions/rust-ir-and-tools-monk.md#monk-build`). The second half of
the port of funk's `crates/funk/tests/build.rs`; `test_monk_build_a.mojo`
has its outputs and its reports.
"""

from std.os import getenv, listdir
from std.os.path import exists, isfile
from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_common import expect, write_executable
from monk_run import (
    SEVEN,
    Ran,
    dir,
    monk,
    monk_in,
    quote,
    read_text,
    run_sh,
    shell,
    write_file,
)


def test_build_needs_one_file_and_one_output() raises:
    var runs: List[List[String]] = [
        ["build", "f.koan"],
        ["build", "f.koan", "-o"],
        ["build", "-o", "a", "-o", "b", "f.koan"],
        ["build", "-o", "a", "f.koan", "g.koan"],
        ["build", "-o", "a"],
    ]
    var whys: List[String] = [
        "build needs -o OUTPUT",
        "-o needs the path",
        "-o may be given once",
        "build takes one FILE",
        "no FILE given",
    ]
    for i in range(len(runs)):
        var ran = monk(runs[i])
        var shown = String(" ").join(runs[i])
        assert_equal(ran.status, 2, shown)
        assert_true(whys[i] in ran.stderr, String(shown, ": ", ran.stderr))


def monk_with(env: String, value: String, args: List[String]) raises -> Ran:
    """Runs monk with `args` and the environment variable `env` set to
    `value`."""
    var argv: List[String] = [value]
    argv.extend(args.copy())
    var script = String(env, '="$1"; export ', env, '; shift; exec "$0" "$@"')
    return run_sh(script, argv)


def test_a_missing_assembler_is_a_tool_error() raises:
    var d = dir("build-no-tools")
    var src = String(d, "/seven.koan")
    write_file(src, SEVEN)
    var exe = String(d, "/seven")
    var ran = monk_with("PATH", d, ["build", "--json", "-o", exe, src])
    assert_equal(ran.status, 2)
    var json = ran.stdout
    assert_true('"verdict":"tool-error"' in json, json)
    assert_true(
        "cannot run the assembler, as: it is not installed" in json, json
    )


def test_an_output_that_starts_with_a_dash_is_a_path() raises:
    var d = dir("build-dash")
    write_file(String(d, "/seven.koan"), SEVEN)
    for output in ["-x", "-h", "--help", "-V", "--version"]:
        var ran = monk_in(d, ["build", "--json", "-o", output, "seven.koan"])
        assert_equal(ran.status, 0, String(output, ": ", ran.stderr))
        assert_true(
            '"verdict":"accepted"' in ran.stdout,
            String(output, ": ", ran.stdout),
        )
        expect(String(d, "/", output), ["@seven"], ["7"])
        assert_true(exists(String(d, "/", output, ".o")), output)


def test_an_output_that_cannot_be_written_is_an_io_error_and_leaves_nothing() raises:
    var d = dir("build-link-fails")
    var src = String(d, "/seven.koan")
    write_file(src, SEVEN)
    var exe = String(d, "/taken")
    shell(String("mkdir ", quote(exe)))
    var ran = monk(["build", "--json", "-o", exe, src])
    assert_equal(ran.status, 2)
    var json = ran.stdout
    assert_true('"verdict":"io-error"' in json, json)
    assert_true(String("cannot write ", exe, ": ") in json, json)
    assert_false(exists(String(exe, ".o")))
    var missing = String(d, "/missing/seven")
    ran = monk(["build", "--json", "-o", missing, src])
    assert_equal(ran.status, 2)
    json = ran.stdout
    assert_true('"verdict":"io-error"' in json, json)
    assert_true("cannot create a temporary directory in " in json, json)
    assert_equal(len(listdir(d)), 2)


def which(tool: String) raises -> String:
    """The path of the program `tool` on `PATH`."""
    for d in getenv("PATH").split(":"):
        var p = String(d, "/", tool)
        if isfile(p):
            return p
    raise Error("no ", tool, " on PATH")


def build_with_a_warning(tool: String) raises -> Tuple[Ran, String]:
    """Builds `SEVEN` with a `tool` on `PATH` that runs the real one, then
    prints a warning. An object file from an earlier build is already at the
    output's path."""
    var d = dir(String("build-", tool, "-warns"))
    var bin = String(d, "/bin")
    shell(String("mkdir ", quote(bin)))
    var shim = String(bin, "/", tool)
    var real = which(tool)
    var script = String(
        "#!/bin/sh\n'",
        real,
        "' \"$@\" || exit\necho '",
        tool,
        ": warning: shim' >&2\n",
    )
    write_executable(shim, script.as_bytes())
    var src = String(d, "/seven.koan")
    write_file(src, SEVEN)
    var exe = String(d, "/seven")
    write_file(String(d, "/seven.o"), "old")
    var path = String(bin, ":", getenv("PATH"))
    var ran = monk_with("PATH", path, ["build", "--json", "-o", exe, src])
    return (ran^, exe)


def test_a_tool_that_warns_fails_the_build_and_leaves_the_outputs_alone() raises:
    for tool in ["as", "ld"]:
        var built = build_with_a_warning(tool)
        var ran = built[0].copy()
        var exe = built[1]
        var json = ran.stdout
        assert_equal(ran.status, 2, String(tool, ": ", json))
        assert_true('"verdict":"tool-error"' in json, json)
        assert_true(String("warned: ", tool, ": warning: shim") in json, json)
        assert_false(exists(exe), tool)
        var object = read_text(String(exe, ".o"))
        assert_equal(object, "old", tool)


def test_the_linker_ignores_its_default_target() raises:
    var d = dir("build-ldemulation")
    var src = String(d, "/seven.koan")
    write_file(src, SEVEN)
    var exe = String(d, "/seven")
    var ran = monk_with("LDEMULATION", "elf_i386", ["build", "-o", exe, src])
    assert_equal(ran.status, 0, ran.stderr)
    expect(exe, ["@seven"], ["7"])


def test_build_does_not_overwrite_its_input() raises:
    var d = dir("build-onto-input")
    var src = String(d, "/seven.koan")
    write_file(src, SEVEN)
    var ran = monk(["build", "-o", src, src])
    assert_equal(ran.status, 2)
    assert_true("would overwrite the input" in ran.stderr)
    assert_equal(read_text(src), SEVEN)
    var exe = String(d, "/seven")
    var input = String(exe, ".o")
    write_file(input, SEVEN)
    ran = monk(["build", "-o", exe, input])
    assert_equal(ran.status, 2)
    assert_equal(read_text(input), SEVEN)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
