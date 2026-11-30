"""The second dialect in tree, `gpu` (ADR-2026-11-09-1545), on the shared
cases of `tests/dialects/gpu.cases`. `lean/KoanTest/Gpu.lean` reads them
too, so the two sides agree on each of them. Each case is read with the
core and `gpu` registered, as `monk` reads it: an accepted case parses,
prints as itself and verifies; an invalid one parses, prints as itself and
does not verify; a malformed one does not parse. The port of funk's
`crates/funk-ir/tests/gpu.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.in_tree import in_tree
from monk_ir.ir.module import Module
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify

comptime CASES = "tests/dialects/gpu.cases"
"""The shared cases."""


@fieldwise_init
struct Case(Copyable, Movable):
    """One shared case: its verdict, its name and its text."""

    var verdict: String
    var name: String
    var text: String


def cases() raises -> List[Case]:
    """The shared cases, in order."""
    var all: String
    with open(CASES, "r") as f:
        all = f.read()
    var out = List[Case]()
    var pieces = all.split("=== ")
    for k in range(1, len(pieces)):
        var piece = pieces[k]
        var nl = piece.find("\n")
        assert_true(Bool(nl), "a case has a first line")
        var head = piece[byte = : nl.value()]
        var text = String(piece[byte = nl.value() + 1 :])
        var sp = head.find(" ")
        assert_true(Bool(sp), "a verdict and a name")
        out.append(
            Case(
                String(head[byte = : sp.value()]),
                String(head[byte = sp.value() + 1 :]),
                text^,
            )
        )
    return out^


def test_the_shared_cases_are_all_read() raises:
    var cs = cases()
    assert_equal(len(cs), 11)
    var accept = 0
    var malformed = 0
    for c in cs:
        if c.verdict == "accept":
            accept += 1
        if c.verdict == "malformed":
            malformed += 1
    assert_equal(accept, 3)
    assert_equal(malformed, 4)


def test_each_case_gets_its_verdict() raises:
    var reg = in_tree()
    for c in cases():
        var m: Module
        try:
            m = parse(c.text, reg)
        except e:
            if c.verdict != "malformed":
                raise Error(
                    String(c.name, ": ", c.verdict, ", but Err(", e, ")")
                )
            continue
        if c.verdict != "accept" and c.verdict != "invalid":
            raise Error(String(c.name, ": ", c.verdict, ", but Ok(())"))
        assert_equal(print_module(m), c.text, c.name)
        var ds = verify(m, reg)
        var shown = String()
        for d in ds:
            shown += String(d, "\n")
        assert_equal(
            len(ds) == 0, c.verdict == "accept", String(c.name, ": ", shown)
        )


def test_each_rejection_names_its_rule() raises:
    var reg = in_tree()
    var rules: List[Tuple[String, String]] = [
        ("an-i64-id", "gives an i32"),
        ("device-module-without-gpu", "the dialect gpu"),
        ("device-memory-not-declared", "memory 3"),
        ("work-group-alloca-of-nothing", "at least one value"),
    ]
    for rule in rules:
        var name = rule[0]
        var needle = rule[1]
        var found = False
        for c in cases():
            if c.name != name:
                continue
            found = True
            var ds = verify(parse(c.text, reg), reg)
            var shown = String()
            for d in ds:
                shown += String(d, "\n")
            assert_equal(len(ds), 1, String(name, ": ", shown))
            assert_true(needle in ds[0].message, String(name, ": ", ds[0]))
            break
        assert_true(found, name)


def test_the_core_alone_reads_no_word_of_gpu() raises:
    var core = core_registry()
    for c in cases():
        if c.verdict != "accept":
            continue
        var parsed = True
        try:
            _ = parse(c.text, core)
        except:
            parsed = False
        assert_true(not parsed, c.name)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
