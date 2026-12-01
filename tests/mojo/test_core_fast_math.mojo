"""The tests of funk's `dialects/core/fast_math.rs`."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.core.fast_math import Flags, effects_of, fast_math_flags
from monk_ir.ir.attr import Attr


def words(ws: List[String]) -> List[Attr]:
    var out = List[Attr]()
    for w in ws:
        out.append(Attr.word(w))
    return out^


def round_rne() -> Attr:
    return Attr.app("round", [Attr.word("rne")])


def decode_err(op: String, attrs: List[Attr]) raises -> String:
    try:
        _ = Flags.decode(op, attrs)
    except e:
        return String(e)
    raise Error("decodes")


def check_err(op: String, attrs: List[Attr]) raises -> String:
    try:
        Flags.decode(op, attrs).check(op)
    except e:
        return String(e)
    raise Error("checks")


def test_flags_decode_as_split_flags_reads_them() raises:
    var attrs = words(["nnan", "nsz"])
    attrs.append(round_rne())
    var f = Flags.decode("fadd", attrs)
    var want: List[Bool] = [True, False, True, False, False]
    assert_true(f.set == want)
    var rest: List[Attr] = [round_rne()]
    assert_true(f.rest == rest)
    var all = words(fast_math_flags())
    assert_true(
        Flags.decode("fneg", all).set == List[Bool](length=5, fill=True)
    )
    var olt = words(["olt"])
    assert_true(
        Flags.decode("fcmp", olt).set == List[Bool](length=5, fill=False)
    )
    var bads: List[List[String]] = [
        ["nsz", "nnan"],
        ["nnan", "nnan"],
        ["reassoc", "contract"],
        ["olt", "ninf"],
    ]
    for bad in bads:
        var e = decode_err("fcmp", words(bad))
        assert_true(e.startswith("fcmp's fast-math flags come first"), e)
    var after: List[Attr] = [round_rne(), Attr.word("nnan")]
    _ = decode_err("fadd", after)


def test_nnan_and_ninf_may_produce_poison_and_nsz_keeps_an_op_pure() raises:
    var cases: List[List[String]] = [
        List[String](),
        ["nnan"],
        ["ninf"],
        ["nsz"],
        ["contract", "reassoc"],
        ["nnan", "ninf", "nsz"],
    ]
    var poison: List[Bool] = [False, True, True, False, False, True]
    for i in range(len(cases)):
        assert_equal(effects_of(words(cases[i])).may_poison, poison[i])


def test_validation_rejects_the_reserved_words() raises:
    var ok = words(["nnan", "ninf", "nsz"])
    Flags.decode("fadd", ok).check("fadd")
    var e = check_err("fadd", words(["nnan", "contract"]))
    assert_true(e.startswith("fadd carries contract:") and "M2" in e, e)
    e = check_err("fcmp", words(["contract", "reassoc"]))
    assert_true(e.startswith("fcmp carries contract and reassoc:"), e)


def test_a_reason_after_the_flags_says_so() raises:
    var f = Flags.decode("fcmp", words(["nnan"]))
    assert_equal(f.after("x"), "x (after its fast-math flags)")
    assert_equal(Flags.decode("fcmp", List[Attr]()).after("x"), "x")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
