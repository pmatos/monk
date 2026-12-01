"""The tests of funk's `crates/funk/src/canonical.rs`: only the whole
canonical text is canonical, and the streamed texts match the printed
one."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.ir.module import Module
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module

from monk.canonical import is_canonical, json_text, printed
from monk.json import Json

comptime TEXT = (
    'func @"a\\u{202e}"() {\n^e:\n  ret @0\n}\n\nlocs {\n  @0 ='
    ' name("q\\"\\n")\n}\n'
)


def module() raises -> Module:
    """The module of TEXT."""
    return parse(TEXT, core_registry())


def test_only_the_whole_canonical_text_is_canonical() raises:
    var m = module()
    var text = String(TEXT)
    var bytes = text.as_bytes()
    assert_true(is_canonical(m, bytes))
    assert_false(is_canonical(m, bytes[: len(bytes) - 1]))
    assert_false(is_canonical(m, String(TEXT, "\n").as_bytes()))
    assert_false(is_canonical(m, text.replace("  ret", "\tret").as_bytes()))
    assert_false(is_canonical(m, String("").as_bytes()))


def test_streamed_texts_match_the_printed_text() raises:
    var m = module()
    assert_equal(printed(m), print_module(m))
    var quoted = Json.str(print_module(m)).render()
    var inside = String(quoted[byte = 1 : quoted.byte_length() - 1])
    assert_equal(json_text(m), inside)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
