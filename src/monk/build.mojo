"""`monk build`: compiles one file with the x86-64 backend into an object
file and an executable. `monk asm`: prints the assembly of the file's
functions (`docs/decisions/rust-ir-and-tools-monk.md`, "monk build" and
"monk asm"). The port of funk's `build.rs`.

Everything up to the backend is here: reading, parsing and validating the
file, the check that an output would not overwrite it, and the report on
each outcome of the backend. The backend itself, `monk_x86_64`, is called
in exactly two places, `lower_with_backend` and `build_with_backend`.
"""

from std.pathlib import Path

from monk_ir.ir.module import Module
from monk_ir.registry.registry import Registry
from monk_ir.verify.diagnostic import Diagnostic

from monk.json import Field, Json
from monk_sys.libc import realpath
from monk.load import load
from monk.report import Kind, Problem, Report, Verdict, file_report, located
from monk_x86_64 import build as backend
from monk_x86_64.build import BuildError
from monk_x86_64.program import compile, object_path as object_path_of


@fieldwise_init
struct Outputs(Copyable, Movable):
    """The paths that a build wrote."""

    var object: String
    """The object file."""
    var executable: String
    """The executable."""


__union Lowered(Copyable, Movable):
    """What the backend made of a valid module for `monk asm`."""

    case program(String)
    case unsupported(List[Diagnostic])


__union Built(Copyable, Movable):
    """What the backend made of a valid module for `monk build`."""

    case outputs(Outputs)
    case unsupported(List[Diagnostic])
    case tool(String)
    case io(String)


def lower_with_backend(m: Module) -> Lowered:
    """The backend's `compile` of `m`: the assembly of the module's
    functions, `Program.module`, or every part that it cannot lower."""
    try:
        return Lowered.program(compile(m).module.copy())
    except ds:
        return Lowered.unsupported(ds^)


def build_with_backend(
    m: Module,
    output: String,
    scripted: Bool = False,
    observer: Optional[String] = None,
    provenance: Bool = False,
) -> Built:
    """The backend's `build` of `m` into the executable `output` and the
    object file next to it."""
    try:
        var o = backend.build(m, output, scripted, observer, provenance)
        return Built.outputs(Outputs(o.object.copy(), o.executable.copy()))
    except e:
        match e:
            case .unsupported(ds):
                return Built.unsupported(ds.copy())
            case .tool(why):
                return Built.tool(why.copy())
            case .io(why):
                return Built.io(why.copy())


def object_path(exe: String) -> String:
    """The path of the object file that goes with the executable `exe`:
    `exe` with `.o` added, as the backend's `object_path` gives it."""
    return String(object_path_of(Path(exe)))


def build_file(
    file: String,
    output: String,
    reg: Registry,
    scripted: Bool = False,
    observer: Optional[String] = None,
    provenance: Bool = False,
) raises -> Report:
    """Builds `file` into the executable `output` and the object file next
    to it. The report names both when the build succeeds. Raises what the
    backend call raises."""
    var m: Module
    try:
        m = load(file, reg)
    except report:
        return report^
    if file != "-" and (
        same_file(file, output) or same_file(file, object_path(output))
    ):
        var why = String(output, " would overwrite the input ", file)
        return file_report(file, Verdict.io_error, [Problem.io(why^)])
    if observer and (
        same_file(observer.value(), output)
        or same_file(observer.value(), object_path(output))
    ):
        var why = String(
            output, " would overwrite the observer object ", observer.value()
        )
        return file_report(file, Verdict.io_error, [Problem.io(why^)])
    var built = build_with_backend(m, output, scripted, observer, provenance)
    match built:
        case .outputs(o):
            var report = file_report(file, Verdict.accepted, List[Problem]())
            report.extra.append(Field("object", Json.str(o.object)))
            report.extra.append(Field("executable", Json.str(o.executable)))
            return report^
        case .unsupported(ds):
            return unsupported(file, ds, m)
        case .tool(why):
            return file_report(file, Verdict.tool_error, [Problem.tool(why)])
        case .io(why):
            return file_report(file, Verdict.io_error, [Problem.io(why)])


def asm_file(
    file: String, reg: Registry, mut assembly: Optional[String]
) raises -> Report:
    """Lowers `file`. Returns the report, which holds the assembly of its
    functions as `text`, and sets `assembly` to it when the file was
    lowered. Raises what the backend call raises."""
    var m: Module
    try:
        m = load(file, reg)
    except report:
        return report^
    var lowered = lower_with_backend(m)
    match lowered:
        case .program(text):
            var report = file_report(file, Verdict.accepted, List[Problem]())
            report.extra.append(Field("text", Json.str(text)))
            assembly = text.copy()
            return report^
        case .unsupported(ds):
            return unsupported(file, ds, m)


def unsupported(file: String, ds: List[Diagnostic], m: Module) -> Report:
    """The report on a module that the backend cannot lower."""
    return file_report(
        file, Verdict.unsupported, located(Kind.unsupported, ds, m.locs)
    )


def same_file(input: String, output: String) -> Bool:
    """Whether `input` and `output` are one file. An output that does not
    exist yet is not the input."""
    var a = String()
    var b = String()
    if realpath(input, a) != 0 or realpath(output, b) != 0:
        return False
    return a == b
