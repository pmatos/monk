"""The tests of funk's `dialects/core/rounding.rs`."""

from std.testing import TestSuite, assert_true

from monk_ir.dialects.core.float_arith import float_arith_table
from monk_ir.dialects.core.rounding import (
    check_rounding,
    decode_rounding,
    rounding_modes,
)
from monk_ir.ir.attr import Attr


def round_of(mode: String) -> Attr:
    return Attr.app("round", [Attr.word(mode)])


def bad_case(
    rounds: Bool, var bad: List[Attr], var why: String
) -> Tuple[Bool, List[Attr], String]:
    return (rounds, bad^, why^)


def decode_err(op: String, rounds: Bool, attrs: List[Attr]) raises -> String:
    try:
        decode_rounding(op, rounds, attrs)
    except e:
        return String(e)
    raise Error("decodes")


def check_err(op: String, attrs: List[Attr]) raises -> String:
    try:
        check_rounding(op, attrs)
    except e:
        return String(e)
    raise Error("checks")


def test_rounding_decodes_as_decode_fbin_reads_it() raises:
    for op in float_arith_table():
        var want = List[Attr]()
        if op[2]:
            want.append(round_of("rne"))
        decode_rounding(op[0], op[2], want)
    for mode in rounding_modes():
        decode_rounding("fadd", True, [round_of(mode)])
    var cases: List[Tuple[Bool, List[Attr], String]] = [
        bad_case(True, List[Attr](), "and has none"),
        bad_case(True, [round_of("up")], "not round(up)"),
        bad_case(True, [round_of("RNE")], "not round(RNE)"),
        bad_case(True, [round_of("rne"), round_of("rne")], "not 2"),
        bad_case(True, [Attr.word("rne")], "not rne"),
        bad_case(True, [Attr.app("round", List[Attr]())], "not round()"),
        bad_case(
            True,
            [Attr.app("round", [Attr.word("rne"), Attr.word("rne")])],
            "not round(rne, rne)",
        ),
        bad_case(False, [round_of("rne")], "takes no attributes"),
    ]
    for c in cases:
        var e = decode_err("fadd", c[0], c[1])
        assert_true(e.startswith("fadd") and c[2] in e, e)


def test_validation_accepts_only_round_rne() raises:
    check_rounding("fadd", [round_of("rne")])
    check_rounding("frem", List[Attr]())
    for mode in rounding_modes():
        if mode == "rne":
            continue
        var e = check_err("sqrt", [Attr.word("nnan"), round_of(mode)])
        assert_true(
            e.startswith("sqrt rounds to nearest even")
            and String("round(", mode, ")") in e,
            e,
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
