"""Helpers shared by the tests of the `monk` executable: the port of what
funk's `crates/funk/tests/common/mod.rs` gives those tests.

A test runs the executable that `MONK_BIN` names, through `sh` with its
standard streams on files (`run_shell` in `monk_sys.libc`), and reads back
what it wrote and its exit status. Files go under `MONK_TEST_TMP`, which
plays the part of Cargo's `CARGO_TARGET_TMPDIR`.
"""

from std.os import getenv
from std.testing import assert_equal

from monk_sys.libc import getpid, run_shell

comptime SEVEN = (
    "func @seven() -> i32 {\n^entry:\n  %c: i32 = const 7 @0\n  ret %c"
    " @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
)
"""A valid module of one function."""

comptime DEAD = (
    "func @f() -> i32 {\n^entry:\n  %c: i32 = const 0 @0\n  ret %c @0\n^dead:\n"
    "  %d: i32 = const 1 @1\n  ret %d @1\n}\n\nlocs {\n  @0 = unknown\n  @1 ="
    ' "f.c":3:1 to 3:9\n}\n'
)
"""A module that parses, with a block that validation rejects as
unreachable."""


@fieldwise_init
struct Ran(Copyable, Movable):
    """What a run of a program gave: its exit status and what it wrote."""

    var status: Int
    """The exit status, or 128 plus the signal that ended the run."""
    var stdout: String
    """What it wrote to standard output."""
    var stderr: String
    """What it wrote to standard error."""


def monk_bin() raises -> String:
    """The path of the monk executable under test."""
    var bin = getenv("MONK_BIN")
    if bin == "":
        raise Error("set MONK_BIN to the monk executable to test")
    return bin


def tmp_root() raises -> String:
    """The directory that the tests write in: one for each process under
    `MONK_TEST_TMP`, since test files run side by side. Each helper makes
    the directories that it writes in with `mkdir -p`."""
    var root = getenv("MONK_TEST_TMP")
    if root == "":
        raise Error("set MONK_TEST_TMP to a directory for the tests' files")
    return String(root, "/", getpid())


def quote(s: StringSpan) -> String:
    """`s` quoted for `sh` as one word."""
    return String("'", String(s).replace("'", "'\\''"), "'")


def replace_first(s: StringSpan, old: StringSpan, new: StringSpan) -> String:
    """`s` with its first `old` replaced by `new`, as Rust's `replacen`
    with a count of 1 gives it."""
    if case .Some(at) = s.find(old):
        return String(
            s[byte=0:at],
            new,
            s[byte = at + old.byte_length() : s.byte_length()],
        )
    return String(s)


def shell(command: String) raises:
    """Runs `command` with `sh` and raises if it fails."""
    var status = run_shell(command)
    if status != 0:
        raise Error("exit ", status, ": ", command)


def dir(name: String) raises -> String:
    """A fresh, empty directory for one test."""
    var d = String(tmp_root(), "/", name)
    var q = quote(d)
    shell(
        String(
            "chmod -R u+rwx ", q, " 2>/dev/null; rm -rf ", q, " && mkdir -p ", q
        )
    )
    return d^


def write_file(path: String, text: StringSpan) raises:
    """Writes `text` to `path`."""
    with open(path, "w") as f:
        f.write(text)


def read_text(path: String) raises -> String:
    """The text of the file `path`."""
    with open(path, "r") as f:
        return f.read()


def file(name: String, text: StringSpan) raises -> String:
    """Writes `text` to a fresh file named `name` and returns its path."""
    var d = String(tmp_root(), "/cli")
    shell(String("mkdir -p ", quote(d)))
    var path = String(d, "/", name)
    write_file(path, text)
    return path^


def run_sh(
    script: String, args: List[String], stdin: StringSpan = ""
) raises -> Ran:
    """Runs `sh -c script` with monk as `$0` and `args` after it, and
    `stdin` as its input; gives what it wrote."""
    var run = String(tmp_root(), "/run")
    shell(String("mkdir -p ", quote(run)))
    var input = String(run, "/stdin")
    var out = String(run, "/stdout")
    var err = String(run, "/stderr")
    write_file(input, stdin)
    var command = String("exec sh -c ", quote(script), " ", quote(monk_bin()))
    for a in args:
        command += String(" ", quote(a))
    command += String(" <", quote(input), " >", quote(out), " 2>", quote(err))
    var status = run_shell(command)
    return Ran(status, read_text(out), read_text(err))


def monk_in(
    cwd: String, args: List[String], stdin: StringSpan = ""
) raises -> Ran:
    """Runs monk with `args` in the directory `cwd`, with `stdin` as its
    input."""
    var script = String("cd ", quote(cwd), ' && exec "$0" "$@"')
    return run_sh(script, args, stdin)


def monk(args: List[String], stdin: StringSpan = "") raises -> Ran:
    """Runs monk with `args` in the current directory and `stdin` as
    input."""
    return run_sh('exec "$0" "$@"', args, stdin)


def check_unwritable_stderr[
    F: def(List[String]) raises -> Ran
](name: String, run: F) raises:
    """Checks how monk exits when it cannot write standard error, with `run`
    starting it that way on its arguments: with 2 when it has a diagnostic
    to write there, as `koan-ref` does, and with its verdict when it has
    none. `name` names the files that the runs read and write."""
    var seven = file(String(name, "-seven.koan"), SEVEN)
    var bad = file(String(name, "-bad.koan"), "func @f(\n")
    var dead = file(String(name, "-dead.koan"), DEAD)
    var out = String(dir(name), "/out")
    var runs: List[List[String]] = [
        ["fmt", bad],
        ["fmt", "--check", bad],
        ["verify", bad],
        ["verify", dead],
        ["build", "-o", out, bad],
        ["build", "-o", out, dead],
        ["fmt", "--json", bad],
        ["verify", "--json", bad],
        ["build", "--json", "-o", out, dead],
        ["fmt", dead],
        ["verify", seven],
        ["--version"],
    ]
    var statuses: List[Int] = [2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0]
    for i in range(len(runs)):
        var ran = run(runs[i])
        assert_equal(ran.status, statuses[i], String(" ").join(runs[i]))
