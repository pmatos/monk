"""Reading, parsing and validating one file, which every command of monk
starts with: the part of funk's `main.rs` that loads a file.
"""

from monk_ir.ir.module import Module
from monk_ir.registry.registry import Registry
from monk_ir.text.parse import parse_bytes
from monk_ir.verify.module import verify

from monk.report import Kind, Problem, Report, Verdict, file_report, located
from monk.streams import read_file, read_stdin


def read(file: String) raises -> List[Byte]:
    """The bytes of `file`, or of standard input for `-`. Raises the
    message of the I/O error that stops the read."""
    if file == "-":
        try:
            return read_stdin()
        except e:
            raise Error("cannot read standard input: ", e)
    try:
        return read_file(file)
    except e:
        raise Error("cannot read ", file, ": ", e)


def load(file: String, reg: Registry) raises Report -> Module:
    """Reads, parses and validates a file: its module. Raises the report
    that rejects it."""
    var bytes: List[Byte]
    try:
        bytes = read(file)
    except why:
        raise file_report(file, Verdict.io_error, [Problem.io(String(why))])
    var m: Module
    try:
        m = parse_bytes(bytes, reg)
    except e:
        raise file_report(file, Verdict.parse_error, [Problem.parse(e^)])
    var ds = verify(m, reg)
    if len(ds) > 0:
        raise file_report(
            file, Verdict.validation_error, located(Kind.validation, ds, m.locs)
        )
    return m^


def verify_file(file: String, reg: Registry) -> Report:
    """The report on `file` from `monk verify`."""
    try:
        _ = load(file, reg)
        return file_report(file, Verdict.accepted, List[Problem]())
    except report:
        return report^
