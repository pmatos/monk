"""The assembly of a module and its executable: the port of funk's `lib.rs`'s
`Program` and `compile`, and of `object_path`.

`compile` lowers a valid module to assembly in GNU `as`'s
AT&T syntax (`docs/decisions/x86-64-backend.md#assembly-and-linking`).
The module's file holds one function per koan function, following the
System V AMD64 calling convention (ADR-2026-10-30-1232), with global
symbols for exported functions, and the runtime helper of
each op that calls one, under local symbols. An executable-only copy of
the module adds bindings so the entry wrappers can run private functions.
The entry file holds the
entry point of an executable that runs one function from the command line
and prints its results
(`docs/decisions/x86-64-backend-executable.md#running-one-function`), on
a stack that covers every call it makes
(`docs/decisions/x86-64-backend-executable.md#the-runs-stack`).

Register allocation is the baseline: every value has a stack slot, and
each op loads its operands and stores its results
(`docs/decisions/x86-64-backend.md#frames-and-slots`). Anything the
backend cannot lower is reported as a `Diagnostic` that carries the IR
location of the op, or of the block for a parameter.
"""

from std.pathlib import Path

from monk_ir.ir.module import Module
from monk_ir.verify.diagnostic import Diagnostic

from monk_x86_64.entry.entry import generate
from monk_x86_64.lower import module as lower


struct Program(Copyable, Equatable, Movable):
    """The assembly of a module: the module's functions, and the entry point
    of an executable that runs them."""

    var module: String
    """The module's functions: the text of the object file."""
    var entry: String
    """The runtime, a wrapper for each function and the table of
    functions."""
    var entry_bindings: String
    """Executable-only aliases for local functions named by the entry wrappers."""

    def __init__(
        out self,
        var module: String,
        var entry: String,
        var entry_bindings: String = "",
    ):
        self.module = module^
        self.entry = entry^
        self.entry_bindings = entry_bindings^


def compile(
    m: Module,
    scripted: Bool = False,
    observer_end: Bool = False,
    provenance: Bool = False,
) raises List[Diagnostic] -> Program:
    """Lowers `m`, which must be valid, or raises every part of it that the
    backend cannot lower. `provenance` makes a scripted test build report
    each pointer's identity to its observer (`lower/provenance.mojo`)."""
    var lowered = lower.module(m, scripted, observer_end, provenance)
    var bindings = String()
    var entry = generate(
        m, lowered.needs, bindings, observer_end, provenance, scripted
    )
    return Program(lowered.text.copy(), entry^, bindings^)


def object_path(exe: Path) -> Path:
    """The path of the object file that goes with the executable `exe`:
    `exe` with `.o` added, so `out/add` gives `out/add.o`."""
    return Path(String(exe, ".o"))
