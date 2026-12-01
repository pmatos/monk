"""The tests of funk's `dialects/core/bitcast.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.bitcast import bitcast
from monk_ir.dialects.core.types import float_type, int_type, ptr_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.registry.spec import OpShape, OpTypes


def decode(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) raises -> OpShape:
    return bitcast().decode(
        "bitcast", OpTypes(attrs.copy(), operands.copy(), results.copy())
    )


def decode_err(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) raises -> String:
    try:
        _ = decode(attrs, operands, results)
    except e:
        return String(e)
    raise Error("decodes")


def pair(
    var operands: List[Type], var results: List[Type]
) -> Tuple[List[Type], List[Type]]:
    return (operands^, results^)


def test_a_float_and_an_integer_of_its_width_decode_both_ways() raises:
    var formats: List[Tuple[UInt32, UInt32]] = [
        (UInt32(5), UInt32(10)),
        (UInt32(8), UInt32(7)),
        (UInt32(8), UInt32(23)),
        (UInt32(11), UInt32(52)),
        (UInt32(15), UInt32(112)),
        (UInt32(2), UInt32(1)),
        (UInt32(1), UInt32(0)),
    ]
    for fm in formats:
        var f: List[Type] = [float_type(fm[0], fm[1])]
        var i: List[Type] = [int_type(1 + fm[0] + fm[1])]
        assert_true(decode(List[Attr](), f, i) == OpShape())
        assert_true(decode(List[Attr](), i, f) == OpShape())


def test_every_other_pair_of_types_does_not_decode() raises:
    var f32 = float_type(8, 23)
    var f64 = float_type(11, 52)
    var i32 = int_type(32)
    var i64 = int_type(64)
    var pairs: List[Tuple[List[Type], List[Type]]] = [
        pair([f32.copy()], [i64.copy()]),
        pair([i64.copy()], [f32.copy()]),
        pair([f64.copy()], [i32.copy()]),
        pair([i32.copy()], [i32.copy()]),
        pair([f32.copy()], [f32.copy()]),
        pair([float_type(5, 10)], [float_type(8, 7)]),
        pair([ptr_type(0)], [i64.copy()]),
        pair([f32.copy(), f32.copy()], [i32.copy()]),
        pair(List[Type](), [i32.copy()]),
        pair([f32.copy()], List[Type]()),
        pair([f32.copy()], [i32.copy(), i32.copy()]),
    ]
    for p in pairs:
        var e = decode_err(List[Attr](), p[0], p[1])
        assert_true(e.startswith("bitcast takes one operand"), e)


def test_bitcast_takes_no_attributes() raises:
    var round = Attr.app("round", [Attr.word("rne")])
    var attrs: List[Attr] = [round^, Attr.word("nuw"), Attr.int(1)]
    for a in attrs:
        var e = decode_err([a.copy()], [float_type(8, 23)], [int_type(32)])
        assert_equal(e, "bitcast takes no attributes")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
