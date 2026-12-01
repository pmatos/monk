"""Helpers shared by the ports of funk's crates/funk-x86-64/tests/branch.rs
and tests/call.rs: compiling a core text to its module's assembly or to
the diagnostics of what the backend cannot lower."""

from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.program import Program, compile
from common import parse_ok
from x86_64_common import compiled


def program_of(text: String) raises -> Program:
    """compile's program of the module that the core text `text` writes,
    or fails the test with its diagnostics."""
    return compiled(parse_ok(text))


def module_asm(text: String) raises -> String:
    """The assembly of the module file of the core text `text`, or fails
    the test with its diagnostics."""
    return program_of(text).module.copy()


def uncompiled(text: String) raises -> List[Diagnostic]:
    """The diagnostics of compiling the module that the core text `text`
    writes, or fails the test when it compiles."""
    var m = parse_ok(text)
    try:
        _ = compile(m)
    except ds:
        return ds^
    raise Error(String("compiled a module it must reject:\n", text))
