"""`monk`, the driver: `monk fmt` prints koan in its canonical form,
`monk verify` checks it, `monk asm` prints the x86-64 assembly of its
functions, and `monk build` compiles it to x86-64. Each reports as text, or
as JSON with `--json` (`docs/decisions/rust-ir-and-tools-monk.md`). The port
of funk's `main.rs`.
"""

from monk_ir.dialects.in_tree import in_tree

from monk.build import asm_file, build_file
from monk.canonical import Streamed
from monk.cli import (
    USAGE,
    VERSION,
    Args,
    FmtMode,
    Request,
    is_fmt_mode,
    parse_args,
)
from monk.fmt import Formatted, fmt_file
from monk_sys.libc import EPIPE, os_error
from monk.load import verify_file
from monk.report import Report, Verdict, problem_text
from monk.streams import Output, move_stdout, stderr, stdout
from monk_ir.text.stream import write_module


@fieldwise_init
struct OutputError(Copyable, Movable):
    """A write to standard output or standard error that failed."""

    var what: String
    """The stream: "standard output" or "standard error"."""
    var errno: Int
    """Why the write failed."""


def put(
    mut out: Output, text: StringSpan, what: StaticString
) raises OutputError:
    """Writes `text` to `out`, the stream `what`."""
    var e = out.write(text)
    if e != 0:
        raise OutputError(String(what), e)


def flush(mut out: Output, what: StaticString) raises OutputError:
    """Flushes `out`, the stream `what`."""
    var e = out.flush()
    if e != 0:
        raise OutputError(String(what), e)


comptime STDOUT = "standard output"
comptime STDERR = "standard error"


def run(args: List[String]) -> Int:
    """Runs monk and returns its exit status. When monk cannot write its
    output, it says so on standard error if it can, and exits with 2.

    It first moves monk's standard output off descriptor 1, which writes to
    standard error from then on, so that the message of a failed check of
    Mojo's runtime goes to standard error, as funk's panics did (#37). It
    makes its duplicate of standard error first, as before the move, so
    monk holds its descriptors in the same order as funk."""
    var err = stderr()
    var out_fd = move_stdout()
    try:
        return run_commands(args, out_fd, err)
    except e:
        # A reader that stopped reading, as `head` does, wants no more
        # output and no message.
        if e.errno != EPIPE:
            _ = err.write(
                String(
                    "monk: cannot write ", e.what, ": ", os_error(e.errno), "\n"
                )
            )
        return 2


def run_commands(
    args: List[String], out_fd: Int, mut err: Output
) raises OutputError -> Int:
    """Runs the command that `args` ask for, writing to standard output, on
    the descriptor `out_fd`, and to `err`. Returns the exit status."""
    var out = stdout(out_fd)
    var request = parse_args(args)
    var a: Args
    match request:
        case .run(given):
            a = given.copy()
        case .help():
            put(out, String(USAGE, "\n"), STDOUT)
            flush(out, STDOUT)
            return 0
        case .version():
            put(out, String("monk ", VERSION, "\n"), STDOUT)
            flush(out, STDOUT)
            return 0
        case .usage(why):
            put(err, String("monk: ", why, "\n\n", USAGE, "\n"), STDERR)
            return 2
    # The core and `gpu`, the second dialect in tree (ADR-2026-11-09-1545).
    var reg = in_tree()
    var status = 0
    for file in a.files:
        var assembly: Optional[String] = None
        var formatted: Optional[Formatted] = None
        var report: Report
        if a.command == "verify":
            report = verify_file(file, reg)
        elif a.command == "asm" or a.command == "build":
            try:
                if a.command == "asm":
                    report = asm_file(file, reg, assembly)
                else:
                    report = build_file(file, a.output.value(), reg)
            except why:
                # As funk does on a panic: an internal error, with exit 2.
                put(err, String("monk: ", why, "\n"), STDERR)
                return 2
        else:
            report = fmt_file(file, a.mode, a.json, reg, formatted)
        var parsed = Bool(formatted)
        var not_canonical = False
        if parsed:
            not_canonical = formatted.value().canonical == Optional(False)
        status = max(status, exit_status(report.verdict, a.mode, not_canonical))
        if a.json:
            if parsed and is_fmt_mode(a.mode, FmtMode.plain):
                stream_json(out, report, formatted.value())
            else:
                put(out, String(report.json(), "\n"), STDOUT)
        else:
            for p in report.problems:
                put(err, String(problem_text(p, file), "\n"), STDERR)
            if parsed and is_fmt_mode(a.mode, FmtMode.plain):
                stream_text(out, formatted.value())
            elif (
                parsed and is_fmt_mode(a.mode, FmtMode.check) and not_canonical
            ):
                put(out, String(file, "\n"), STDOUT)
            if assembly:
                put(out, assembly.value(), STDOUT)
    flush(out, STDOUT)
    return status


def exit_status(verdict: Verdict, mode: FmtMode, not_canonical: Bool) -> Int:
    """The exit status that one file's verdict asks for."""
    if verdict == Verdict.accepted:
        return 1 if is_fmt_mode(mode, FmtMode.check) and not_canonical else 0
    if (
        verdict == Verdict.parse_error
        or verdict == Verdict.validation_error
        or verdict == Verdict.unsupported
    ):
        return 1
    return 2


def stream_text(mut out: Output, f: Formatted) raises OutputError:
    """Streams the canonical text of `f`'s module to standard output."""
    var sink = Streamed(Pointer(to=out), False)
    _ = write_module(sink, f.module)
    var e = sink.finish()
    if e != 0:
        raise OutputError(STDOUT, e)


def stream_json(
    mut out: Output, report: Report, f: Formatted
) raises OutputError:
    """Streams `fmt --json`'s report on `f`, with the canonical text of its
    module as `text`, to standard output."""
    var sink = Streamed(Pointer(to=out), True)
    _ = sink.raw(report.json_open())
    _ = sink.raw(',"text":"')
    _ = write_module(sink, f.module)
    _ = sink.raw('"}\n')
    var e = sink.finish()
    if e != 0:
        raise OutputError(STDOUT, e)
