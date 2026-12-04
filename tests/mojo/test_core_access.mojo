"""Tests of the port of funk's `dialects/core/access.rs`."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.core.access import access_attrs, check_access, orderings
from monk_ir.ir.attr import Attr
from monk_ir.ir.int import Integer


def align(a: Int128) -> Attr:
    """The attribute `align(a)`."""
    return Attr.app("align", [Attr.int(a)])


def access_error(
    op: String, ordering: String, align: Optional[Integer]
) -> Optional[String]:
    """The error that `check_access` raises, or `None` when it raises none."""
    try:
        check_access(op, ordering, align)
        return None
    except e:
        return String(e)


def test_every_ordering_decodes_with_or_without_an_alignment() raises:
    for o in orderings():
        for aligns in [True, False]:
            var a = access_attrs([Attr.word(o)], aligns)
            assert_true(a, o)
            assert_equal(a.value().ordering, o)
            assert_false(a.value().align, o)
        var attrs: List[Attr] = [Attr.word(o), align(4)]
        assert_false(access_attrs(attrs, False), o)
        var a = access_attrs(attrs, True)
        assert_true(a, o)
        assert_equal(a.value().ordering, o)
        assert_true(a.value().align, o)
        assert_equal(String(a.value().align.value()), "4", o)
    assert_equal(len(orderings()), 7)


def test_other_attributes_do_not_decode() raises:
    var bads: List[List[Attr]] = [
        List[Attr](),
        [Attr.word("relaxed")],
        [align(4), Attr.word("nonatomic")],
        [Attr.word("nonatomic"), align(-4)],
        [Attr.word("nonatomic"), Attr.int(4)],
    ]
    for bad in bads:
        assert_false(access_attrs(bad, True), String(len(bad)))


def test_volatile_is_one_scalar_access_attribute_before_alignment() raises:
    for ordering in orderings():
        var plain: List[Attr] = [Attr.word(ordering)]
        var attrs: List[Attr] = [Attr.word(ordering), Attr.word("volatile")]
        var a = access_attrs(attrs, True, allows_volatile=True)
        assert_true(a)
        assert_true(a.value().is_volatile)
        assert_false(a.value().align)
        assert_false(
            access_attrs(plain, True, allows_volatile=True).value().is_volatile
        )
        assert_false(access_attrs(attrs, False))
        attrs.append(align(4))
        a = access_attrs(attrs, True, allows_volatile=True)
        assert_true(a)
        assert_true(a.value().is_volatile)
        assert_equal(String(a.value().align.value()), "4")
    var bads: List[List[Attr]] = [
        [Attr.word("volatile"), Attr.word("nonatomic")],
        [Attr.word("nonatomic"), align(4), Attr.word("volatile")],
        [Attr.word("nonatomic"), Attr.word("volatile"), Attr.word("volatile")],
    ]
    for bad in bads:
        assert_false(access_attrs(bad, True, allows_volatile=True))


def ok(a: String) raises -> Optional[String]:
    """The error of a nonatomic `store` aligned to `a`, if any."""
    var n = Integer.parse(a)
    assert_true(n, "canonical")
    return access_error("store", "nonatomic", n)


def test_validation_accepts_only_nonatomic_and_valid_alignments() raises:
    assert_false(access_error("store", "nonatomic", None))
    for a in ["1", "8388608"]:
        assert_false(ok(a), a)
    for a in ["0", "3", "12", "16777216", "18446744073709551618"]:
        assert_true(ok(a), a)
    var os = orderings()
    for i in range(1, len(os)):
        var e = access_error("store", os[i], None)
        assert_true(e, os[i])
        assert_true(e.value().startswith("store is nonatomic in M1"), e.value())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
