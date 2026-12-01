"""`monk fmt`: prints a module in its canonical form, checks whether a file
holds it, or rewrites the file all at once
(`docs/decisions/rust-ir-and-tools-monk.md#monk-fmt`): the part of funk's
`main.rs` that formats.
"""

from monk_ir.ir.module import Module
from monk_ir.registry.registry import Registry
from monk_ir.text.parse import parse_bytes
from monk_ir.text.stream import Sink, write_module

from monk.canonical import is_canonical
from monk.cli import FmtMode, is_fmt_mode
from monk.json import Field, Json
from monk_sys.libc import (
    EEXIST,
    O_CLOEXEC,
    O_CREAT,
    O_EXCL,
    O_WRONLY,
    S_IFMT,
    S_IFREG,
    close,
    fchmod,
    fsync,
    open_path,
    os_error,
    realpath,
    rename,
    stat_mode,
    unlink,
    write_all,
)
from monk.report import Problem, Report, Verdict, file_report
from monk.load import read


@fieldwise_init
struct Formatted(Copyable, Movable):
    """A file that parsed: its module, and whether the file holds its
    canonical text, when monk needs to know."""

    var module: Module
    """The file's module."""
    var canonical: Optional[Bool]
    """Whether the file holds the module's canonical text, when asked."""


def fmt_file(
    file: String,
    mode: FmtMode,
    json: Bool,
    reg: Registry,
    mut formatted: Optional[Formatted],
) -> Report:
    """Formats one file. Returns the report and sets `formatted` to its
    module if the file parsed. Only plain `fmt` without `--json` does not
    need to know whether the file is canonical."""
    var bytes: List[Byte]
    try:
        bytes = read(file)
    except why:
        return file_report(file, Verdict.io_error, [Problem.io(String(why))])
    var m: Module
    try:
        m = parse_bytes(bytes, reg)
    except e:
        return file_report(file, Verdict.parse_error, [Problem.parse(e^)])
    var canonical: Optional[Bool] = None
    if not is_fmt_mode(mode, FmtMode.plain) or json:
        canonical = is_canonical(m, bytes)
    var report = file_report(file, Verdict.accepted, List[Problem]())
    if canonical:
        report.extra.append(Field("canonical", Json.bool_(canonical.value())))
    # Mojo evaluates both sides of an `and` that holds an Optional.
    if is_fmt_mode(mode, FmtMode.write) and canonical == Optional(False):
        try:
            replace(file, m)
        except why:
            report.verdict = Verdict.io_error
            report.problems.append(Problem.io(String(why)))
    formatted = Formatted(m^, canonical)
    return report^


def cannot(file: String, why: String) -> Error:
    """The error of a rewrite of `file` that failed for `why`."""
    return Error("cannot write ", file, ": ", why)


def replace(file: String, m: Module) raises:
    """Replaces the contents of `file` with the canonical text of `m` all at
    once: streams the text into a new temporary file next to it, gives it
    the file's permissions, then renames it over the file, so a failed write
    leaves the file as it was. A file that monk may not write is left alone,
    as is anything already at a temporary name."""
    var target = String()
    var err = realpath(file, target)
    if err != 0:
        raise cannot(file, os_error(err))
    var mode = 0
    err = stat_mode(target, mode)
    if err != 0:
        raise cannot(file, os_error(err))
    if (mode & S_IFMT) != S_IFREG:
        raise cannot(file, "it is not a regular file")
    var probe = open_path(target, O_WRONLY | O_CLOEXEC)
    if probe < 0:
        raise cannot(file, os_error(-probe))
    close(probe)
    var tmp = String()
    var fd = create_temp(target, tmp)
    if fd < 0:
        raise cannot(file, os_error(-fd))
    err = write_temp(fd, m, mode & 0o7777)
    if err != 0:
        _ = unlink(tmp)
        raise Error("cannot write ", tmp, ": ", os_error(err))
    err = rename(tmp, target)
    if err != 0:
        _ = unlink(tmp)
        raise cannot(file, os_error(err))


def create_temp(target: String, mut tmp: String) -> Int:
    """Creates a new file next to `target`, named after it, readable only by
    its owner, and sets `tmp` to its path. Returns its descriptor, or minus
    the errno. Never opens a path that exists, so a file or a link already
    there is not touched, and concurrent runs each get their own."""
    var dir = String(".")
    var name = target.copy()
    if case .Some(slash) = target.rfind("/"):
        dir = String(target[byte=0:slash]) if slash > 0 else String("/")
        name = String(target[byte = slash + 1 : target.byte_length()])
    if not dir.endswith("/"):
        dir += "/"
    var n = 0
    while True:
        tmp = String(dir, ".", name, ".monk-fmt.", n, ".tmp")
        var fd = open_path(tmp, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0o600)
        if fd >= 0 or fd != -EEXIST or n >= 999:
            return fd
        n += 1


def write_temp(fd: Int, m: Module, permissions: Int) -> Int:
    """Writes the canonical text of `m` to the temporary file `fd` through a
    buffer, gives it `permissions`, syncs it and closes it. Returns 0, or
    the errno of the step that failed."""
    var sink = FileSink(fd)
    var err = 0
    if not write_module(sink, m) or not sink.flush():
        err = sink.error
    if err == 0:
        err = fchmod(fd, permissions)
    if err == 0:
        err = fsync(fd)
    close(fd)
    return err


comptime FILE_CAPACITY = 8192
"""The buffer of a file that `--write` writes, as Rust's `BufWriter` has
it by default."""


struct FileSink(Sink):
    """A descriptor written through a buffer of `FILE_CAPACITY` bytes. The
    first failed write stops it."""

    var fd: Int
    """The descriptor."""
    var buf: List[Byte]
    """Bytes not yet written."""
    var error: Int
    """The errno of the first failed write, or 0."""

    def __init__(out self, fd: Int):
        """A buffer onto `fd`."""
        self.fd = fd
        self.buf = List[Byte]()
        self.error = 0

    def put(mut self, piece: StringSpan) -> Bool:
        """Buffers `piece`, writing the buffer out when it is full."""
        var data = piece.as_bytes()
        if len(self.buf) + len(data) > FILE_CAPACITY and not self.flush():
            return False
        if len(data) >= FILE_CAPACITY:
            self.error = write_all(self.fd, data)
            return self.error == 0
        self.buf.extend(data)
        return True

    def flush(mut self) -> Bool:
        """Writes out the buffer."""
        if self.error == 0 and len(self.buf) > 0:
            self.error = write_all(self.fd, Span(self.buf))
            self.buf.clear()
        return self.error == 0
