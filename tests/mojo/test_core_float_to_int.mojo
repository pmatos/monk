"""The tests of funk's `dialects/core/float_to_int.rs`."""

from std.testing import TestSuite, assert_true

from monk_ir.dialects.core.float_to_int import float_to_int, float_to_int_ops
from monk_ir.dialects.core.types import float_type, int_type, ptr_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.registry.spec import OpShape, OpTypes


def decode(
    name: String, attrs: List[Attr], operands: List[Type], results: List[Type]
) raises -> OpShape:
    return float_to_int(name).decode(
        name, OpTypes(attrs.copy(), operands.copy(), results.copy())
    )


def decode_err(
    name: String, attrs: List[Attr], operands: List[Type], results: List[Type]
) raises -> String:
    try:
        _ = decode(name, attrs, operands, results)
    except e:
        return String(e)
    raise Error("decodes")


def pair(
    var operands: List[Type], var results: List[Type]
) -> Tuple[List[Type], List[Type]]:
    return (operands^, results^)


def test_a_float_of_any_format_decodes_to_an_integer_of_any_width() raises:
    var formats: List[Tuple[UInt32, UInt32]] = [
        (UInt32(5), UInt32(10)),
        (UInt32(8), UInt32(7)),
        (UInt32(8), UInt32(23)),
        (UInt32(11), UInt32(52)),
        (UInt32(15), UInt32(112)),
        (UInt32(2), UInt32(1)),
    ]
    var widths: List[UInt32] = [1, 7, 8, 32, 33, 64, 128]
    for name in float_to_int_ops():
        for f in formats:
            for w in widths:
                var got = decode(
                    name, List[Attr](), [float_type(f[0], f[1])], [int_type(w)]
                )
                assert_true(
                    got == OpShape(),
                    String(name, " float<", f[0], ",", f[1], "> i", w),
                )


def test_every_other_pair_of_types_does_not_decode() raises:
    var f32 = float_type(8, 23)
    var i32 = int_type(32)
    for name in float_to_int_ops():
        var pairs: List[Tuple[List[Type], List[Type]]] = [
            pair([f32.copy()], [f32.copy()]),
            pair([i32.copy()], [i32.copy()]),
            pair([i32.copy()], [f32.copy()]),
            pair([ptr_type(0)], [i32.copy()]),
            pair([f32.copy()], [ptr_type(0)]),
            pair([f32.copy(), f32.copy()], [i32.copy()]),
            pair(List[Type](), [i32.copy()]),
            pair([f32.copy()], List[Type]()),
            pair([f32.copy()], [i32.copy(), i32.copy()]),
        ]
        for p in pairs:
            var e = decode_err(name, List[Attr](), p[0], p[1])
            assert_true(e.startswith(String(name, " takes one operand")), e)


def test_a_conversion_to_an_integer_takes_no_attribute() raises:
    var f: List[Type] = [float_type(8, 23)]
    var i: List[Type] = [int_type(32)]
    for name in float_to_int_ops():
        var bads: List[List[Attr]] = [
            [Attr.app("round", [Attr.word("rne")])],
            [Attr.app("round", [Attr.word("rtz")])],
            [Attr.word("rtz")],
            [Attr.word("nsw")],
        ]
        for bad in bads:
            var e = decode_err(name, bad, f, i)
            assert_true(e.startswith(name), e)


def test_a_conversion_to_an_integer_may_produce_poison() raises:
    var types = OpTypes(List[Attr](), [float_type(11, 52)], [int_type(64)])
    for name in float_to_int_ops():
        var e = float_to_int(name).effects(name, types)
        assert_true(e.may_poison and not e.may_ub and not e.control, name)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
