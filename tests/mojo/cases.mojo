"""Readers of the shared case files of `tests/dialects/` and helpers for
the tests that run them: the case reader that funk's `item_kinds.rs`,
`region_kind_cases.rs`, `dialect_set.rs` and `use_once.rs` each define.

A case file starts each case with a line of `=== `, a verdict and a name;
the text of the case is every line after that one, up to the next case.
"""

from std.testing import assert_true

from monk_ir.ir.module import Module
from monk_ir.registry.errors import RegistryError
from monk_ir.registry.registry import Dialect, Registry
from monk_ir.text.errors import ParseError
from monk_ir.text.parse import parse
from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.module import verify


@fieldwise_init
struct Case(Copyable, Movable):
    """One case of a case file: its verdict, its name and its text."""

    var verdict: String
    """The word after `=== `, such as `accept` or `reject`."""
    var name: String
    """The case's name."""
    var text: String
    """The case's text."""

    def accept(self) -> Bool:
        """Whether the case's verdict is `accept`."""
        return self.verdict == "accept"


def read_cases(path: String) raises -> List[Case]:
    """The cases of the file at `path`, relative to the repository's
    root."""
    var all: String
    with open(path, "r") as f:
        all = f.read()
    var pieces = all.split("=== ")
    var out = List[Case]()
    for i in range(1, len(pieces)):
        var piece = String(pieces[i])
        var nl = piece.find("\n")
        if not nl:
            raise Error(String("a case has a first line: ", piece))
        var head = String(piece[byte = : nl.value()])
        var text = String(piece[byte = nl.value() + 1 :])
        var sp = head.find(" ")
        if not sp:
            raise Error(String("a verdict and a name: ", head))
        out.append(
            Case(
                String(head[byte = : sp.value()]),
                String(head[byte = sp.value() + 1 :]),
                text^,
            )
        )
    return out^


def find_case(cases: List[Case], name: String) raises -> Case:
    """The case named `name`."""
    for c in cases:
        if c.name == name:
            return c.copy()
    raise Error(String("no case is named ", name))


def parse_or_fail(
    text: String, reg: Registry, what: String = ""
) raises -> Module:
    """Parses `text` with `reg`, or fails the test with the parse error."""
    try:
        return parse(text, reg)
    except e:
        raise Error(String(what, ": ", e, "\n", text))


def parse_error(text: String, reg: Registry) raises -> ParseError:
    """The parse error of a text that `reg` must reject."""
    try:
        _ = parse(text, reg)
    except e:
        return e^
    raise Error(String("parsed a text it must reject:\n", text))


def register_error(mut reg: Registry, var d: Dialect) raises -> RegistryError:
    """Why `reg` refuses to register `d`."""
    try:
        reg.register(d^)
    except e:
        return e^
    raise Error("registered a dialect it must refuse")


def messages_of(ds: List[Diagnostic]) -> List[String]:
    """The messages of the diagnostics `ds`."""
    var out = List[String]()
    for d in ds:
        out.append(d.message)
    return out^


def shown(ds: List[Diagnostic]) -> String:
    """The diagnostics `ds`, one per line, for a failing assertion."""
    var out = String()
    for d in ds:
        out += String(d, "\n")
    return out^


def assert_lines(
    got: List[String], want: List[String], what: String = ""
) raises:
    """Asserts that `got` is `want`, showing both when it is not."""
    var same = len(got) == len(want)
    if same:
        for i in range(len(got)):
            if got[i] != want[i]:
                same = False
    if not same:
        var g = String()
        for s in got:
            g += String("  ", s, "\n")
        var w = String()
        for s in want:
            w += String("  ", s, "\n")
        assert_true(False, String(what, "\ngot:\n", g, "want:\n", w))


def any_contains(got: List[String], needle: String) -> Bool:
    """Whether a line of `got` holds `needle`."""
    for s in got:
        if needle in s:
            return True
    return False
