"""Tests of monk_ir.dialects.core.arith: the tests of funk's
`dialects/core/arith.rs`."""

from std.testing import assert_true, TestSuite

from monk_ir.dialects.core.arith import decode_flags, wrap_flag_sets
from monk_ir.ir.attr import Attr


def flags(words: List[String]) -> String:
    """Why `add` with these flags does not decode, or the empty string
    when it does."""
    var attrs = List[Attr]()
    for w in words:
        attrs.append(Attr.word(w))
    try:
        decode_flags("add", attrs)
    except e:
        return String(e)
    return ""


def check_bad(words: List[String], why: String) raises:
    """Asserts that `add` with these flags does not decode, for a reason
    that holds `why`."""
    var e = flags(words)
    assert_true(e != "" and why in e, e)


def test_flags_decode_as_decode_wrap_reads_them() raises:
    for ok in wrap_flag_sets():
        assert_true(flags(ok) == "", String(flags(ok)))
    check_bad(["nsw", "nuw"], "nuw before nsw")
    check_bad(["nuw", "nuw"], "nuw more than once")
    check_bad(["nsw", "nsw"], "nsw more than once")
    check_bad(["nuw", "nsw", "nsw"], "nsw more than once")
    check_bad(["nuw", "nsw", "nuw"], "nuw more than once")
    check_bad(["exact"], "not exact")
    check_bad(["nuw", "exact"], "not exact")
    check_bad(["NSW"], "not NSW")
    var e: String = ""
    try:
        decode_flags("mul", [Attr.int(1)])
    except why:
        e = String(why)
    assert_true("mul's attributes are its flags" in e, e)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
