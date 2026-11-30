"""Checks shared by the ports of funk's integration tests. funk's
`extern_decl.rs`, `global.rs` and `aggregate.rs` each define their own
`messages`, `round_trips` and `rejected_at`, and `layout.rs` the first
two, all the same; `assert_messages` stands for their `assert_eq!` on
messages, and `shown` for `{ds:#?}` in the ports of `verify_builder.rs`,
`verify_text.rs`, `signatures.rs` and `layout.rs`."""

from std.testing import assert_equal, assert_true

from monk_ir.text.printer import print_module
from monk_ir.verify.diagnostic import Diagnostic
from common import diagnostics, parse_err, parse_ok


def shown(ds: List[Diagnostic]) -> String:
    """The diagnostics `ds`, one per line, for a failing assertion."""
    var out = String()
    for d in ds:
        out += String(d, "\n")
    return out^


def messages(text: String) raises -> List[String]:
    """The message of each diagnostic of a text that parses."""
    var out = List[String]()
    for d in diagnostics(text):
        out.append(d.message)
    return out^


def assert_messages(got: List[String], want: List[String]) raises:
    """Asserts that the messages `got` are `want`, in order."""
    var text = String("got:\n")
    for m in got:
        text += String(m, "\n")
    text += "want:\n"
    for m in want:
        text += String(m, "\n")
    assert_true(got == want, text)


def round_trips(text: String) raises:
    """Asserts that `text` parses and prints as itself."""
    assert_equal(print_module(parse_ok(text)), text)


def rejected_at(text: String, col: Int, needle: String) raises:
    """Asserts that `text` is a parse error at line 1, column `col`, for a
    reason that holds `needle`."""
    var e = parse_err(text)
    var context = String(text, ": ", e)
    assert_equal(e.pos.line, 1, context)
    assert_equal(e.pos.col, col, context)
    assert_true(needle in e.reason, context)
