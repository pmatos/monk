"""Helpers shared by the integration tests: the port of funk's
`crates/funk-ir/tests/common/mod.rs`. The tests run from the root of the
repository."""

from std.os import abort, listdir
from std.testing import assert_true

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.ir.module import Module
from monk_ir.text.errors import ParseError
from monk_ir.text.parse import parse
from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.module import verify

comptime KOAN_DIR = "tests/koan"
"""The directory of the shared koan test texts."""


def koan_files(dir: String) raises -> List[Tuple[String, String]]:
    """The `.koan` files of a directory of `tests/koan/`, sorted by name,
    each with its text."""
    var path = String(KOAN_DIR, "/", dir)
    var names = List[String]()
    for name in listdir(path):
        if name.endswith(".koan"):
            names.append(name)
    sort(names)
    var files = List[Tuple[String, String]]()
    for name in names:
        with open(String(path, "/", name), "r") as f:
            files.append((name, f.read()))
    assert_true(len(files) > 0, String(dir, " holds .koan files"))
    return files^


def parse_ok(text: String) raises -> Module:
    """Parses with the core dialect, or fails the test."""
    try:
        return parse(text, core_registry())
    except e:
        raise Error(String(e, "\n", text))


def parse_err(text: String) raises -> ParseError:
    """The parse error of a text that the core parser must reject."""
    try:
        _ = parse(text, core_registry())
    except e:
        return e^
    raise Error(String("parsed a text it must reject:\n", text))


def diagnostics(text: String) raises -> List[Diagnostic]:
    """The diagnostics of a text that parses with the core dialect."""
    return verify(parse_ok(text), core_registry())


def one_func(func: String) -> String:
    """Wraps the body of one function in a module whose table has `@0`."""
    return String(func, "\nlocs {\n  @0 = unknown\n}\n")


def rejects(text: String, needle: String) raises -> List[Diagnostic]:
    """Asserts that a text parses and is rejected only by a diagnostic whose
    message holds `needle`."""
    var ds = diagnostics(text)
    for d in ds:
        if needle in d.message:
            return ds^
    var shown = String()
    for d in ds:
        shown += String(d, "\n")
    raise Error(
        String("expected a diagnostic with ", needle, ", got\n", shown, text)
    )
