"""Tests of the division and remainder ops: the port of the tests of funk's
`dialects/core/div.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.div import decode_flags, division_ops
from monk_ir.ir.attr import Attr


def flags(op: String, attrs: List[Attr]) raises:
    """Checks the flags of `op` as the table of division ops says it reads
    them."""
    var exact = False
    for entry in division_ops():
        if entry[0] == op and entry[1]:
            exact = True
    decode_flags(op, exact, attrs)


def flags_error(op: String, attrs: List[Attr]) raises -> String:
    """Why the flags `attrs` of `op` do not decode; raises if they do."""
    try:
        flags(op, attrs)
    except e:
        return String(e)
    raise Error(String(op, " decoded its flags"))


def words(ws: List[String]) -> List[Attr]:
    """The word attributes `ws`."""
    var out = List[Attr]()
    for w in ws:
        out.append(Attr.word(w))
    return out^


def single(var a: Attr) -> List[Attr]:
    """The one attribute `a`."""
    return [a^]


def test_flags_decode_as_decode_exact_reads_them() raises:
    var sdivs: List[String] = ["sdiv", "udiv"]
    for op in sdivs:
        flags(op, List[Attr]())
        flags(op, words(["exact"]))
        var bad: List[Tuple[List[Attr], String]] = [
            (words(["exact", "exact"]), "exact more than once"),
            (words(["exact", "exact", "exact"]), "exact more than once"),
            (words(["nsw"]), "flag is exact, not nsw"),
            (words(["exact", "nuw"]), "flag is exact, not nuw"),
            (words(["EXACT"]), "not EXACT"),
            (single(Attr.int(1)), "attributes are its flag exact, not 1"),
            (single(Attr.string("exact")), "attributes are its flag"),
            (single(Attr.sym("exact")), "attributes are its flag"),
            (
                single(Attr.app("exact", List[Attr]())),
                "attributes are its flag",
            ),
        ]
        for b in bad:
            var e = flags_error(op, b[0])
            assert_true(e.startswith(op) and b[1] in e, String(op, ": ", e))
    var rems: List[String] = ["srem", "urem"]
    for op in rems:
        flags(op, List[Attr]())
        var bad: List[List[Attr]] = [
            words(["exact"]),
            words(["nsw"]),
            single(Attr.int(0)),
            single(Attr.app("exact", List[Attr]())),
        ]
        for b in bad:
            assert_equal(flags_error(op, b), String(op, " takes no attributes"))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
