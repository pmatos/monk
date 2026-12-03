"""Running GNU `as` and `ld`
(`docs/decisions/x86-64-backend.md#assembly-and-linking`), and the temporary
directory that holds what they read and write on the way to the outputs: the
port of funk's `tools.rs`.

`as` and `ld` are told the target, x86-64, on their command lines, so a
default from their configuration or the environment, such as
`LDEMULATION`, does not change what they build.

monk runs each tool as `/bin/sh -c 'exec TOOL ... </dev/null >OUT 2>ERR'`,
as the human ruled on 2026-11-30 (pmatos/monk#1): Mojo's `Process.run`
cannot capture a child's output, and the shell's redirections can, with
safe code only. The tool gets no standard input, as under Rust's
`Command::output`. A shell that cannot find the tool exits with 127, and
one that cannot run it with 126. monk waits for the shell with
`monk_sys.libc.wait_status`, which keeps the flag of a core dump that
Rust's `ExitStatus` shows and `Process.wait` drops.
"""

from std.os import listdir
from std.os.path import isdir, islink
from std.os.process import Process

from monk_sys.libc import (
    EEXIST,
    getpid,
    mkdir,
    os_error,
    rmdir,
    unlink,
    wait_status,
)

from monk_x86_64.paths import join
from monk_x86_64.files import read_file

comptime DYNAMIC_LINKER = "/lib64/ld-linux-x86-64.so.2"
"""The dynamic loader of x86-64 Linux, as the psABI names it."""

comptime ENTRY_SYMBOL = "__funk_start"
"""The runtime's entry point, as `entry/runtime_s.mojo` names it."""


def assemble(
    source: String, object: String, extra: Optional[String] = None
) raises:
    """Assemble one source, followed by `extra` when supplied, into `object`."""
    var argv: List[String] = [
        "as",
        "--64",
        "-o",
        operand(object),
        operand(source),
    ]
    if extra:
        argv.append(operand(extra.value()))
    run("the assembler, as", argv, object)


def link(objects: List[String], exe: String, libc: Bool) raises:
    """Links `objects` into the x86-64 executable `exe`, whose entry point
    is the runtime's `__funk_start`. Without `libc` it is static and links
    nothing else (`docs/decisions/x86-64-backend.md#assembly-and-linking`).
    With `libc` it is linked against the host's shared C library, `-lc`,
    and loaded by the dynamic loader
    (`docs/decisions/x86-64-backend.md#linking-with-the-host-c-library`)."""
    var argv: List[String] = ["ld", "-m", "elf_x86_64"]
    if libc:
        argv.append("--dynamic-linker")
        argv.append(DYNAMIC_LINKER)
    else:
        argv.append("-static")
    argv.append("-o")
    argv.append(operand(exe))
    argv.append("-e")
    argv.append(ENTRY_SYMBOL)
    for o in objects:
        argv.append(operand(o))
    if libc:
        argv.append("-lc")
    run("the linker, ld", argv, exe)


def operand(path: String) -> String:
    """`path` as a tool's operand: a relative path that starts with `-`
    gets `./` in front, so the tool does not read it as an option."""
    if path.startswith("-"):
        return join(".", path)
    return path


def quote(s: String) -> String:
    """`s` quoted for `sh` as one word."""
    return String("'", s.replace("'", "'\\''"), "'")


def run(what: String, argv: List[String], capture: String) raises:
    """Runs a tool, the program `argv[0]` with the arguments after it. It
    fails when it cannot start, when it exits with an error, and when it
    prints anything, such as a warning. What it prints goes to two files
    named `capture` with `.stdout` and `.stderr` added, which `run`
    removes once it has read them."""
    var out_path = String(capture, ".stdout")
    var err_path = String(capture, ".stderr")
    var command = String("exec")
    for a in argv:
        command += String(" ", quote(a))
    command += String(" </dev/null >", quote(out_path), " 2>", quote(err_path))
    var status: Int
    try:
        var child = Process.run("/bin/sh", ["-c", command])
        status = wait_status(Int(child.child_pid))
        # Destroyed only now: its destructor waits for the child too, and
        # finds it reaped.
        _ = child^
    except e:
        _ = unlink(out_path)
        _ = unlink(err_path)
        raise Error("cannot run ", what, ": ", e)
    if status < 0:
        _ = unlink(out_path)
        _ = unlink(err_path)
        raise Error("cannot run ", what, ": ", os_error(-status))
    var code: Optional[Int] = None
    if (status & 0x7F) == 0:
        code = (status >> 8) & 0xFF
    var said = List[String]()
    for path in [err_path, out_path]:
        var text: String
        try:
            text = String(from_utf8_lossy=read_file(path))
        except:
            text = String()
        _ = unlink(path)
        var line = rust_trim(text).replace("\n", " | ")
        if line != "":
            said.append(line^)
    if code == Optional(127):
        raise Error(
            "cannot run ",
            what,
            ": it is not installed; monk build needs GNU binutils",
        )
    if code == Optional(126):
        raise Error("cannot run ", what, ": ", os_error(13))
    var joined = String(" | ").join(said)
    if code == Optional(0):
        if joined == "":
            return
        raise Error(what, " warned: ", joined)
    raise Error(what, " failed (", exit_status(status), "): ", joined)


def exit_status(status: Int) -> String:
    """How Rust's `ExitStatus` shows the end of a process whose wait
    status, as `waitpid` gives it, is `status`."""
    var low = status & 0x7F
    if low == 0:
        return String("exit status: ", (status >> 8) & 0xFF)
    if low != 0x7F:
        var shown = String("signal: ", low, signal_name(low))
        if (status & 0x80) != 0:
            shown += " (core dumped)"
        return shown
    return String("unrecognised wait status: ", status, " ", hex(status))


def signal_name(signal: Int) -> String:
    """The name that Rust's `ExitStatus` shows after a signal's number on
    x86-64 Linux, such as ` (SIGSEGV)`, or nothing for a signal it does
    not name."""
    var names: List[String] = [
        "SIGHUP",
        "SIGINT",
        "SIGQUIT",
        "SIGILL",
        "SIGTRAP",
        "SIGABRT",
        "SIGBUS",
        "SIGFPE",
        "SIGKILL",
        "SIGUSR1",
        "SIGSEGV",
        "SIGUSR2",
        "SIGPIPE",
        "SIGALRM",
        "SIGTERM",
        "SIGSTKFLT",
        "SIGCHLD",
        "SIGCONT",
        "SIGSTOP",
        "SIGTSTP",
        "SIGTTIN",
        "SIGTTOU",
        "SIGURG",
        "SIGXCPU",
        "SIGXFSZ",
        "SIGVTALRM",
        "SIGPROF",
        "SIGWINCH",
        "SIGIO",
        "SIGPWR",
        "SIGSYS",
    ]
    if signal < 1 or signal > len(names):
        return ""
    return String(" (", names[signal - 1], ")")


def is_rust_whitespace(c: Int) -> Bool:
    """Whether the code point `c` is white space as Rust's
    `char::is_whitespace` reads it: Unicode's White_Space property."""
    return (
        (c >= 0x09 and c <= 0x0D)
        or c == 0x20
        or c == 0x85
        or c == 0xA0
        or c == 0x1680
        or (c >= 0x2000 and c <= 0x200A)
        or c == 0x2028
        or c == 0x2029
        or c == 0x202F
        or c == 0x205F
        or c == 0x3000
    )


def rust_trim(s: String) -> String:
    """`s` without the white space at either end, as Rust's `str::trim`
    gives it."""
    var start = -1
    var end = 0
    var at = 0
    for cp in s.codepoint_slices():
        var n = cp.byte_length()
        var c = -1
        for v in cp.codepoints():
            c = Int(v)
        if not is_rust_whitespace(c):
            if start < 0:
                start = at
            end = at + n
        at += n
    if start < 0:
        return String()
    return String(s[byte=start:end])


struct TempDir(Movable):
    """A new, empty directory, removed with everything in it when the value
    is destroyed. Mojo destroys a value after its last use, so a caller that
    only joins names to it ends with `close`, which keeps it until then."""

    var path: String
    """The directory."""

    def __init__(out self, path: String):
        """The directory `path`, which the caller has just created."""
        self.path = path

    @staticmethod
    def new_in(base: String) raises -> TempDir:
        """Creates a hidden directory in `base`, with a name that nothing
        uses yet, readable only by its owner."""
        var pid = getpid()
        var n = 0
        while True:
            var dir = join(base, String(".monk-build.", pid, ".", n))
            var e = mkdir(dir, 0o700)
            if e == 0:
                return TempDir(dir)
            if e == EEXIST and n < 9999:
                n += 1
                continue
            raise Error(
                "cannot create a temporary directory in ",
                base,
                ": ",
                os_error(e),
            )

    def join(self, name: String) -> String:
        """The path of `name` in the directory."""
        return join(self.path, name)

    def close(deinit self):
        """Removes the directory, with everything in it, now."""
        remove_all(self.path)

    def __deinit__(deinit self):
        """Removes the directory, with everything in it."""
        remove_all(self.path)


def remove_all(path: String):
    """Removes the directory `path` with everything in it, as far as it
    can, as Rust's `remove_dir_all` does; a symbolic link in it is removed,
    not followed."""
    var scan: List[String] = [path]
    var dirs = List[String]()
    while len(scan) > 0:
        var dir = scan.pop()
        dirs.append(dir)
        var names: List[String]
        try:
            names = listdir(dir)
        except:
            continue
        for name in names:
            var p = join(dir, name)
            if isdir(p) and not islink(p):
                scan.append(p)
            else:
                _ = unlink(p)
    for i in range(len(dirs) - 1, -1, -1):
        _ = rmdir(dirs[i])
