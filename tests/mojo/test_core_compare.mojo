"""The tests of funk's `dialects/core/compare.rs`."""

from std.testing import TestSuite, assert_true

from monk_ir.dialects.core.compare import (
    decode_predicate,
    decode_predicate_of,
    float_predicates,
    predicates,
)
from monk_ir.ir.attr import Attr


def words(ws: List[String]) -> List[Attr]:
    var out = List[Attr]()
    for w in ws:
        out.append(Attr.word(w))
    return out^


def bad_case(
    var attrs: List[Attr], var why: String
) -> Tuple[List[Attr], String]:
    return (attrs^, why^)


def icmp_err(attrs: List[Attr]) raises -> String:
    try:
        decode_predicate(attrs)
    except e:
        return String(e)
    raise Error("decodes")


def fcmp_err(attrs: List[Attr]) raises -> String:
    try:
        decode_predicate_of("fcmp", float_predicates(), attrs)
    except e:
        return String(e)
    raise Error("decodes")


def test_predicates_decode_as_op_decode_reads_them() raises:
    for p in predicates():
        decode_predicate(words([p]))
    var cases: List[Tuple[List[Attr], String]] = [
        bad_case(words(List[String]()), "and has none"),
        bad_case(words(["slt", "slt"]), "not 2"),
        bad_case(words(["slt", "sgt"]), "not 2"),
        bad_case(words(["nsw", "slt"]), "not 2"),
        bad_case(words(["lt"]), "not lt"),
        bad_case(words(["SLT"]), "not SLT"),
        bad_case(words(["true"]), "not true"),
        bad_case(words(["nsw"]), "not nsw"),
        bad_case([Attr.int(1)], "attribute is its predicate, not 1"),
        bad_case([Attr.string("slt")], "attribute is its predicate"),
        bad_case([Attr.sym("slt")], "attribute is its predicate"),
        bad_case([Attr.app("slt", List[Attr]())], "attribute is its predicate"),
    ]
    for c in cases:
        var e = icmp_err(c[0])
        assert_true(e.startswith("icmp") and c[1] in e, e)


def test_float_predicates_decode_as_op_decode_reads_them() raises:
    for p in float_predicates():
        decode_predicate_of("fcmp", float_predicates(), words([p]))
    var cases: List[Tuple[List[Attr], String]] = [
        bad_case(words(List[String]()), "and has none"),
        bad_case(words(["olt", "olt"]), "not 2"),
        bad_case(words(["slt"]), "not slt"),
        bad_case(words(["eq"]), "not eq"),
        bad_case(words(["true"]), "not true"),
        bad_case(words(["false"]), "not false"),
        bad_case(words(["OLT"]), "not OLT"),
        bad_case([Attr.int(1)], "attribute is its predicate, not 1"),
    ]
    for c in cases:
        var e = fcmp_err(c[0])
        assert_true(e.startswith("fcmp") and c[1] in e, e)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
