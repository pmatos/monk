"""What monk reports for each file, as text for people and as JSON for
agents (`docs/decisions/rust-ir-and-tools-monk.md#report-format`): the port
of funk's `report.rs`.

The JSON report of a file says whether the parser rejected it
(`parse-error`), validation rejected it (`validation-error`), the backend
cannot lower it (`unsupported`), or all accepted it (`accepted`). A parse
error carries a text position; a validation error and an unsupported part
carry the IR location of the op or block they are about.
"""

from monk_ir.ir.location import LocTable, write_location
from monk_ir.text.errors import ParseError
from monk_ir.verify.diagnostic import Diagnostic

from monk.json import Field, Json


@fieldwise_init
struct Verdict(Equatable, ImplicitlyCopyable, Movable):
    """The verdict on one file."""

    var value: Int
    """Which verdict: one of the constants below."""

    comptime accepted = Verdict(0)
    """Every check accepted the file."""
    comptime parse_error = Verdict(1)
    """The parser rejected the file."""
    comptime validation_error = Verdict(2)
    """Validation rejected the module."""
    comptime unsupported = Verdict(3)
    """The backend cannot lower part of the module."""
    comptime io_error = Verdict(4)
    """`monk` could not read or write a file."""
    comptime tool_error = Verdict(5)
    """The assembler or the linker could not run, or failed."""

    def name(self) -> String:
        """The verdict's name in a JSON report."""
        if self == Verdict.accepted:
            return "accepted"
        if self == Verdict.parse_error:
            return "parse-error"
        if self == Verdict.validation_error:
            return "validation-error"
        if self == Verdict.unsupported:
            return "unsupported"
        if self == Verdict.io_error:
            return "io-error"
        return "tool-error"


@fieldwise_init
struct Kind(Equatable, ImplicitlyCopyable, Movable):
    """What a problem with an IR location is."""

    var value: Int
    """Which kind: one of the constants below."""

    comptime validation = Kind(0)
    """A broken rule of validation."""
    comptime unsupported = Kind(1)
    """A part of a valid module that the backend cannot lower."""

    def name(self) -> String:
        """The kind's name in a JSON report."""
        return "validation-error" if self == Kind.validation else "unsupported"

    def text(self) -> String:
        """The kind's name in a text report."""
        return "validation error" if self == Kind.validation else "unsupported"


@fieldwise_init
struct Located(Copyable, Movable):
    """A problem at an IR location, with the printed location its reference
    stands for."""

    var kind: Kind
    """What the problem is."""
    var diagnostic: Diagnostic
    """The problem and where it is."""
    var shown: Optional[String]
    """The location the diagnostic's reference stands for, as the table
    prints it, or None when the table lacks the reference."""


__union Problem(Copyable, Movable):
    """One thing wrong with a file."""

    case parse(ParseError)
    case located(Located)
    case io(String)
    case tool(String)


def located(kind: Kind, ds: List[Diagnostic], locs: LocTable) -> List[Problem]:
    """Problems of a module, with their locations resolved through its
    table. A reference's first entry is the one that counts."""
    var table = Dict[UInt32, Int]()
    for i in range(len(locs.entries)):
        var r = locs.entries[i].key.value
        if r not in table:
            table[r] = i
    var out = List[Problem]()
    for d in ds:
        var shown: Optional[String] = None
        if d.loc:
            var at = table.get(d.loc.value().value)
            if at:
                var s = String()
                write_location(s, locs.entries[at.value()].loc)
                shown = s^
        out.append(Problem.located(Located(kind, d.copy(), shown^)))
    return out^


def problem_text(p: Problem, file: StringSpan) -> String:
    """The problem as one line for people."""
    match p:
        case .parse(e):
            return String(
                file,
                ":",
                e.pos.line,
                ":",
                e.pos.col,
                ": parse error: ",
                e.reason,
            )
        case .io(why):
            return String(file, ": error: ", why)
        case .tool(why):
            return String(file, ": error: ", why)
        case .located(l):
            ref d = l.diagnostic
            var path = d.path()
            var line = String(file, ": ", l.kind.text())
            if len(path) > 0:
                line += " in "
                for i in range(len(path)):
                    if i > 0:
                        line += " "
                    line += path[i]
            line.write(": ", d.message)
            if d.loc:
                if l.shown:
                    line.write(
                        " (at ", d.loc.value(), " = ", l.shown.value(), ")"
                    )
                else:
                    line.write(" (at ", d.loc.value(), ")")
            return line^


def opt(s: Optional[String]) -> Json:
    """A string that may be missing, as JSON: the string, or null."""
    if s:
        return Json.str(s.value())
    return Json.null()


def problem_json(p: Problem) -> Json:
    """The problem as JSON."""
    match p:
        case .parse(e):
            return Json.obj(
                [
                    Field("kind", Json.str("parse-error")),
                    Field("message", Json.str(e.reason)),
                    Field("line", Json.num(UInt64(e.pos.line))),
                    Field("column", Json.num(UInt64(e.pos.col))),
                ]
            )
        case .io(why):
            return Json.obj(
                [
                    Field("kind", Json.str("io-error")),
                    Field("message", Json.str(why)),
                ]
            )
        case .tool(why):
            return Json.obj(
                [
                    Field("kind", Json.str("tool-error")),
                    Field("message", Json.str(why)),
                ]
            )
        case .located(l):
            ref d = l.diagnostic
            var op = Json.null()
            if d.op:
                op = Json.num(UInt64(d.op.value()))
            var loc = Json.null()
            if d.loc:
                loc = Json.obj(
                    [
                        Field("ref", Json.num(UInt64(d.loc.value().value))),
                        Field("location", opt(l.shown)),
                    ]
                )
            return Json.obj(
                [
                    Field("kind", Json.str(l.kind.name())),
                    Field("message", Json.str(d.message)),
                    Field("func", opt(d.func)),
                    Field("block", opt(d.block)),
                    Field("op", op^),
                    Field("loc", loc^),
                ]
            )


@fieldwise_init
struct Report(Movable):
    """The report on one file."""

    var file: String
    """The file, as given."""
    var verdict: Verdict
    """The verdict on it."""
    var problems: List[Problem]
    """What is wrong with it."""
    var extra: List[Field]
    """Further fields of the JSON report, such as `fmt`'s `canonical`."""

    def json(self) -> String:
        """The report as one line of JSON."""
        var diagnostics = List[Json]()
        for p in self.problems:
            diagnostics.append(problem_json(p))
        var fields: List[Field] = [
            Field("file", Json.str(self.file)),
            Field("verdict", Json.str(self.verdict.name())),
            Field("diagnostics", Json.arr(diagnostics)),
        ]
        for f in self.extra:
            fields.append(f.copy())
        return Json.obj(fields).render()

    def json_open(self) -> String:
        """The JSON report without the brace that closes it, for a caller
        that streams one more field after it."""
        var j = self.json()
        return String(j[byte = 0 : j.byte_length() - 1])


def file_report(
    file: StringSpan, verdict: Verdict, var problems: List[Problem]
) -> Report:
    """The report on `file`, with no fields beyond the common ones yet."""
    return Report(String(file), verdict, problems^, List[Field]())
