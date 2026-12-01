"""The tests of funk's `dialects/core/int_to_float.rs`."""

from std.testing import TestSuite, assert_true

from monk_ir.dialects.core.int_to_float import int_to_float, int_to_float_ops
from monk_ir.dialects.core.types import float_type, int_type, ptr_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.registry.spec import OpShape, OpTypes
from rounding_check import assert_every_mode_decodes_and_only_rne_validates


def rne() -> Attr:
    return Attr.app("round", [Attr.word("rne")])


def decode(
    name: String, attrs: List[Attr], operands: List[Type], results: List[Type]
) raises -> OpShape:
    return int_to_float(name).decode(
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


def test_an_integer_of_any_width_decodes_to_a_float_of_any_format() raises:
    var formats: List[Tuple[UInt32, UInt32]] = [
        (UInt32(5), UInt32(10)),
        (UInt32(8), UInt32(7)),
        (UInt32(8), UInt32(23)),
        (UInt32(11), UInt32(52)),
        (UInt32(15), UInt32(112)),
        (UInt32(2), UInt32(1)),
    ]
    var widths: List[UInt32] = [1, 7, 8, 32, 33, 64, 128]
    for name in int_to_float_ops():
        for w in widths:
            for f in formats:
                var got = decode(
                    name, [rne()], [int_type(w)], [float_type(f[0], f[1])]
                )
                assert_true(
                    got == OpShape(),
                    String(name, " i", w, " float<", f[0], ",", f[1], ">"),
                )


def test_every_other_pair_of_types_does_not_decode() raises:
    var f32 = float_type(8, 23)
    var i32 = int_type(32)
    for name in int_to_float_ops():
        var pairs: List[Tuple[List[Type], List[Type]]] = [
            pair([f32.copy()], [f32.copy()]),
            pair([i32.copy()], [i32.copy()]),
            pair([f32.copy()], [i32.copy()]),
            pair([ptr_type(0)], [f32.copy()]),
            pair([i32.copy(), i32.copy()], [f32.copy()]),
            pair(List[Type](), [f32.copy()]),
            pair([i32.copy()], List[Type]()),
            pair([i32.copy()], [f32.copy(), f32.copy()]),
        ]
        for p in pairs:
            var e = decode_err(name, [rne()], p[0], p[1])
            assert_true(e.startswith(String(name, " takes one operand")), e)


def test_a_conversion_needs_a_rounding_mode() raises:
    var i: List[Type] = [int_type(32)]
    var f: List[Type] = [float_type(8, 23)]
    for name in int_to_float_ops():
        var bads: List[List[Attr]] = [
            List[Attr](),
            [Attr.app("round", [Attr.word("up")])],
            [rne(), rne()],
            [Attr.word("nsw")],
        ]
        for bad in bads:
            var e = decode_err(name, bad, i, f)
            assert_true(e.startswith(name) and "round(" in e, e)


def test_every_mode_decodes_and_validation_accepts_only_rne() raises:
    for name in int_to_float_ops():
        assert_every_mode_decodes_and_only_rne_validates(
            int_to_float(name), [int_type(32)], [float_type(8, 23)]
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
