"""Helpers shared by the ports of funk's
`crates/funk-x86-64/tests/results.rs` and `results_i128.rs`: a module of
some functions, and checks of the assembly that `compile` gives."""

from std.testing import assert_true

from monk_ir.ir.module import Module
from common import parse_ok


def module_with(funcs: String, locs: String) raises -> Module:
    """The module of the functions `funcs` whose location table holds the
    entries `locs`, one `  @N = ...\n` a line, or fails the test."""
    return parse_ok(String(funcs, "\nlocs {\n", locs, "}\n"))


def assert_has(asm: String, lines: List[String]) raises:
    """Fails the test unless `asm` holds `lines` one after the other,
    each after a tab and before a newline."""
    var want = String()
    for l in lines:
        want += String("\t", l, "\n")
    assert_true(want in asm, String(want, "\nnot in\n", asm))


def after(text: String, marker: String) raises -> String:
    """The part of `text` after its first `marker`, or fails the test if
    `text` has none."""
    var at = text.find(marker)
    assert_true(Bool(at), String(marker, " not in\n", text))
    var start = at.value() + marker.byte_length()
    return String(text[byte = start : text.byte_length()])


def before(text: String, marker: String) raises -> String:
    """The part of `text` before its first `marker`, or fails the test if
    `text` has none."""
    var at = text.find(marker)
    assert_true(Bool(at), String(marker, " not in\n", text))
    return String(text[byte = 0 : at.value()])
