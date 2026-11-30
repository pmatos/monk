"""Tests of monk_ir.dialects.core.align: the tests of funk's
`dialects/core/align.rs`."""

from std.testing import assert_equal, assert_false, assert_true, TestSuite

from monk_ir.dialects.core.align import check_align, decode_align
from monk_ir.ir.attr import Attr


def align(a: Int128) -> Attr:
    return Attr.app("align", [Attr.int(a)])


def test_decodes_no_attribute_or_one_align() raises:
    var none = decode_align([])
    assert_true(Bool(none) and not none.value())
    var four = decode_align([align(4)])
    assert_equal(four.value().value().text, "4")
    var bads: List[List[Attr]] = [
        [align(-4)],
        [Attr.int(4)],
        [align(4), align(4)],
        [Attr.app("align", [])],
        [Attr.app("aligned", [Attr.int(4)])],
    ]
    for bad in bads:
        assert_false(Bool(decode_align(bad)))


def ok(a: String) -> Bool:
    try:
        check_align("load", a)
        return True
    except:
        return False


def test_checks_a_power_of_two_up_to_the_limit() raises:
    for a in ["1", "4", "8388608"]:
        assert_true(ok(a), a)
    for a in ["0", "3", "16777216", "36893488147419103232"]:
        assert_false(ok(a), a)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
