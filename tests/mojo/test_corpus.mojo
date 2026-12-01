"""Round trips on the shared texts of `tests/koan/`, read with the
dialects that `monk` reads: the core and `gpu` (ADR-2026-11-09-1545). The
port of funk's `crates/funk-ir/tests/corpus.rs`."""

from std.collections import Dict
from std.testing import assert_equal, assert_true, TestSuite

from common import koan_files
from monk_ir.dialects.in_tree import in_tree
from monk_ir.ir.module import Module
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify


def parse_ok(text: String) raises -> Module:
    """Parses with the core and `gpu`, or fails the test. `common.parse_ok`
    reads the core alone, for the tests of the core's own texts."""
    try:
        return parse(text, in_tree())
    except e:
        raise Error(String(e, "\n", text))


def canonical_texts() raises -> List[Tuple[String, String]]:
    """The canonical texts: those of `canonical/`, and the modules ported
    from LLVM's tests, in `llvm/` (ADR-2026-11-03-0643)."""
    var texts = koan_files("canonical")
    for p in koan_files("llvm"):
        texts.append((String("llvm/", p[0]), p[1]))
    return texts^


def test_canonical_texts_print_back_byte_for_byte() raises:
    for p in canonical_texts():
        var name = p[0]
        var text = p[1]
        var m = parse_ok(text)
        assert_equal(print_module(m), text, name)
        assert_true(parse_ok(print_module(m)) == m, name)


def test_canonical_texts_are_valid() raises:
    var reg = in_tree()
    for p in canonical_texts():
        var ds = verify(parse_ok(p[1]), reg)
        var shown = String()
        for d in ds:
            shown += String(d, "\n")
        assert_equal(len(ds), 0, String(p[0], ": ", shown))


def test_noncanonical_inputs_parse_to_their_canonical_form() raises:
    var canonical = Dict[String, String]()
    for p in koan_files("canonical"):
        canonical[p[0]] = p[1]
    for p in koan_files("noncanonical"):
        var name = p[0]
        var text = p[1]
        var found = canonical.get(name)
        assert_true(Bool(found), String("canonical/", name, " exists"))
        var expected = found.value()
        assert_true(text != expected, String(name, " is not canonical"))
        assert_true(parse_ok(text) == parse_ok(expected), name)
        assert_equal(print_module(parse_ok(text)), expected, name)


def test_layouts_the_hooks_forbid_parse_to_the_same_module() raises:
    """Layouts that the repository's hooks keep out of committed files."""
    for p in canonical_texts():
        var name = p[0]
        var text = p[1]
        var m = parse_ok(text)
        var variants: List[String] = [
            String(text.rstrip("\n")),
            text.replace("\n", "  \n"),
            text.replace("\n", "\t\n") + "\n\n",
            text + "// a comment at the very end, with no line feed",
        ]
        for v in variants:
            assert_true(parse_ok(v) == m, String(name, ": ", v))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
