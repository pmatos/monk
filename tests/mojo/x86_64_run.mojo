"""Helpers shared by the tests of the x86-64 backend that build and run
executables: the parts of funk's tests that use `Command` and
`CARGO_TARGET_TMPDIR`.

A program runs through `sh` with its standard streams on files
(`run_shell` in `monk_sys.libc`), and no standard input, as Rust's
`Command::output` gives it. Files go under `MONK_TEST_TMP`, which plays
the part of Cargo's `CARGO_TARGET_TMPDIR`.
"""

from std.os import getenv

from monk_ir.ir.module import Module
from monk_sys.libc import getpid, run_shell
from monk_x86_64.build import BuildError, Outputs, build, build_program
from monk_x86_64.files import read_file
from monk_x86_64.program import Program
from monk_run import Ran, quote, shell, tmp_root
from x86_64_common import shown


def temp_dir() -> String:
    """The system's directory for temporary files, as Rust's
    `env::temp_dir` gives it: `TMPDIR`, or `/tmp`."""
    var dir = getenv("TMPDIR")
    if dir == "":
        return "/tmp"
    return dir


def fresh_dir(name: String) raises -> String:
    """A fresh, empty directory named `name` under `MONK_TEST_TMP`."""
    var d = String(tmp_root(), "/", name)
    var q = quote(d)
    shell(
        String(
            "chmod -R u+rwx ", q, " 2>/dev/null; rm -rf ", q, " && mkdir -p ", q
        )
    )
    return d^


def run_limited(
    limits: List[String], exe: String, args: List[String]
) raises -> Ran:
    """Runs `exe` with `args` after `sh` sets each of `limits`, such as
    `-s 8192`, and gives what it wrote. The status is the exit status, or
    128 plus the number of the signal that ended the run."""
    # One directory per process: test files run side by side.
    var run = String(tmp_root(), "/x86-run-", getpid())
    shell(String("mkdir -p ", quote(run)))
    var out = String(run, "/stdout")
    var err = String(run, "/stderr")
    var command = String()
    for l in limits:
        command += String("ulimit ", l, " && ")
    command += String("exec ", quote(exe))
    for a in args:
        command += String(" ", quote(a))
    command += String(" </dev/null >", quote(out), " 2>", quote(err))
    var status = run_shell(String("exec sh -c ", quote(command)))
    return Ran(status, text_of(out), text_of(err))


def text_of(path: String) raises -> String:
    """The text of the file `path`, read through `monk_sys.libc`: a test
    that builds may not also call the standard library's `open`, whose
    declaration of C's `open` clashes with `monk_sys.libc`'s."""
    return String(from_utf8_lossy=read_file(path))


def run(exe: String, args: List[String]) raises -> Ran:
    """Runs `exe` with `args` and gives what it wrote."""
    return run_limited(List[String](), exe, args)


def holds(path: String, s: String) raises -> Bool:
    """Whether the file `path` holds the bytes of `s`."""
    var bytes = read_file(path)
    var needle = s.as_bytes()
    var n = len(needle)
    for i in range(len(bytes) - n + 1):
        var same = True
        for k in range(n):
            if bytes[i + k] != needle[k]:
                same = False
                break
        if same:
            return True
    return False


def why(e: BuildError) -> String:
    """The reason that a failed build gives, as one string."""
    match e:
        case .unsupported(ds):
            return String("unsupported:\n", shown(ds))
        case .tool(said):
            return String("tool error: ", said)
        case .io(said):
            return String("I/O error: ", said)


def built(m: Module, exe: String) raises -> Outputs:
    """`build`'s outputs of `m` as the executable `exe`, or fails the test
    with why the build failed."""
    try:
        return build(m, exe)
    except e:
        raise Error(why(e))


def built_program(program: Program, exe: String) raises -> Outputs:
    """`build_program`'s outputs of `program` as the executable `exe`, or
    fails the test with why the build failed."""
    try:
        return build_program(program, exe)
    except e:
        raise Error(why(e))
