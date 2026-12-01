"""Helpers shared by the tests of the x86-64 backend's memory families:
lowering a core text to its module's assembly or its diagnostics."""

from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.lower import module as lower
from common import parse_ok
from x86_64_common import shown


def lowered(text: String) raises -> String:
    """The assembly of the module that the core text `text` writes, or
    fails the test with its diagnostics."""
    var m = parse_ok(text)
    try:
        return lower.module(m).text.copy()
    except ds:
        raise Error(String("lowering failed:\n", shown(ds)))


def unlowered(text: String) raises -> List[Diagnostic]:
    """The diagnostics of lowering the module that the core text `text`
    writes, or fails the test when it is lowered."""
    var m = parse_ok(text)
    try:
        _ = lower.module(m)
    except ds:
        return ds^
    raise Error(String("lowered a module it must reject:\n", text))


def body(func: String) raises -> String:
    """The assembly of a module of one function, `func`, whose table has
    `@0`."""
    return lowered(String(func, "\n\nlocs {\n  @0 = unknown\n}\n"))


def matches(text: String, needle: String) -> Int:
    """How many times `needle` occurs in `text`, without overlaps."""
    var n = 0
    var at = 0
    while True:
        var found = text.find(needle, at)
        if not found:
            return n
        n += 1
        at = found.value() + needle.byte_length()
