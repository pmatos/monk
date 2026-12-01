"""Helpers shared by the x86-64 backend's tests: they turn the backend's
typed errors into test failures."""

from monk_ir.ir.module import Func, Module
from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.lower import module as lower
from monk_x86_64.lower.module import funcs
from monk_x86_64.lower.stack import Need
from monk_x86_64.program import Program, compile
from common import parse_ok


def shown(ds: List[Diagnostic]) -> String:
    """The diagnostics, one per line."""
    var out = String()
    for d in ds:
        out += String(d, "\n")
    return out^


def compiled(m: Module) raises -> Program:
    """compile's program of `m`, or fails the test with its diagnostics."""
    try:
        return compile(m)
    except ds:
        raise Error(String("compile failed:\n", shown(ds)))


def lowered_needs(text: String) raises -> List[Need]:
    """The stack needs that lowering the core text `text` gives, or fails
    the test with its diagnostics."""
    var m = parse_ok(text)
    try:
        return lower.module(m).needs.copy()
    except ds:
        raise Error(String("lowering failed:\n", shown(ds)))


def all_funcs(text: String) raises -> List[Func]:
    """The functions of the core text `text`, in order."""
    return funcs(parse_ok(text))
