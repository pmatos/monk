"""The tests of funk's `dialects/core/float_convert.rs`."""

from std.testing import TestSuite, assert_true

from monk_ir.dialects.core.float_convert import (
    convert,
    float_conversions,
    fptrunc,
)
from monk_ir.dialects.core.types import float_type, int_type, ptr_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.module import Module
from monk_ir.registry.spec import OpContext, OpShape, OpTypes
from rounding_check import assert_every_mode_decodes_and_only_rne_validates


def rne() -> Attr:
    return Attr.app("round", [Attr.word("rne")])


def attrs(name: String) -> List[Attr]:
    if name == "fpext":
        return List[Attr]()
    return [rne()]


def types(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) -> OpTypes:
    return OpTypes(attrs.copy(), operands.copy(), results.copy())


def formats() -> List[Tuple[UInt32, UInt32]]:
    return [
        (UInt32(5), UInt32(10)),
        (UInt32(8), UInt32(7)),
        (UInt32(8), UInt32(23)),
        (UInt32(11), UInt32(52)),
        (UInt32(15), UInt32(112)),
        (UInt32(2), UInt32(1)),
    ]


def pair(
    var operands: List[Type], var results: List[Type]
) -> Tuple[List[Type], List[Type]]:
    return (operands^, results^)


def decode_err(name: String, op: OpTypes) raises -> String:
    try:
        _ = convert(name).decode(name, op)
    except e:
        return String(e)
    raise Error("decodes")


def check_err(name: String, cx: OpContext, op: OpTypes) raises -> String:
    try:
        convert(name).check(name, cx, op)
    except e:
        return String(e)
    raise Error("checks")


def checks(name: String, cx: OpContext, op: OpTypes) -> Bool:
    try:
        convert(name).check(name, cx, op)
    except:
        return False
    return True


def context() -> OpContext:
    return OpContext(Module().symbols(), "f", List[Type]())


def test_any_two_formats_decode() raises:
    for name in float_conversions():
        var a = attrs(name)
        for source in formats():
            for target in formats():
                var x: List[Type] = [float_type(source[0], source[1])]
                var r: List[Type] = [float_type(target[0], target[1])]
                var got = convert(name).decode(name, types(a, x, r))
                assert_true(got == OpShape(), name)


def test_every_other_pair_of_types_does_not_decode() raises:
    var f32 = float_type(8, 23)
    var f64 = float_type(11, 52)
    var i32 = int_type(32)
    for name in float_conversions():
        var a = attrs(name)
        var pairs: List[Tuple[List[Type], List[Type]]] = [
            pair([i32.copy()], [f64.copy()]),
            pair([f32.copy()], [i32.copy()]),
            pair([ptr_type(0)], [f64.copy()]),
            pair([f32.copy(), f32.copy()], [f64.copy()]),
            pair(List[Type](), [f64.copy()]),
            pair([f32.copy()], List[Type]()),
            pair([f32.copy()], [f64.copy(), f64.copy()]),
        ]
        for p in pairs:
            var e = decode_err(name, types(a, p[0], p[1]))
            assert_true(e.startswith(String(name, " takes one operand")), e)


def test_fpext_has_no_attribute_and_fptrunc_needs_a_rounding_mode() raises:
    var x: List[Type] = [float_type(8, 23)]
    var r: List[Type] = [float_type(11, 52)]
    var e = decode_err("fpext", types([rne()], x, r))
    assert_true(e.startswith("fpext"), e)
    var bads: List[List[Attr]] = [
        List[Attr](),
        [Attr.app("round", [Attr.word("up")])],
        [rne(), rne()],
    ]
    for bad in bads:
        e = decode_err("fptrunc", types(bad, r, x))
        assert_true(e.startswith("fptrunc") and "round(" in e, e)


def test_fptrunc_decodes_every_mode_and_validation_accepts_only_rne() raises:
    assert_every_mode_decodes_and_only_rne_validates(
        fptrunc(), [float_type(11, 52)], [float_type(8, 23)]
    )


def test_every_pair_of_two_formats_takes_exactly_one_op() raises:
    var cx = context()
    for source in formats():
        for target in formats():
            var x: List[Type] = [float_type(source[0], source[1])]
            var r: List[Type] = [float_type(target[0], target[1])]
            var valid = List[String]()
            for name in float_conversions():
                if checks(name, cx, types(attrs(name), x, r)):
                    valid.append(name)
            var want = List[String]()
            var same = source[0] == target[0] and source[1] == target[1]
            if not same and source[0] <= target[0] and source[1] <= target[1]:
                want.append("fpext")
            elif not same:
                want.append("fptrunc")
            assert_true(valid == want, String(x[0], " to ", r[0]))


def test_bf16_and_f16_take_fptrunc_both_ways() raises:
    var cx = context()
    var f16: List[Type] = [float_type(5, 10)]
    var bf16: List[Type] = [float_type(8, 7)]
    var ways: List[Tuple[List[Type], List[Type]]] = [
        pair(f16.copy(), bf16.copy()),
        pair(bf16.copy(), f16.copy()),
    ]
    for w in ways:
        var e = check_err("fpext", cx, types(List[Attr](), w[0], w[1]))
        assert_true(e.startswith("fpext converts to another format"), e)
        assert_true(checks("fptrunc", cx, types([rne()], w[0], w[1])))
    var f32: List[Type] = [float_type(8, 23)]
    var e = check_err("fptrunc", cx, types([rne()], f32, f32))
    assert_true(e.endswith("not from f32 to f32"), e)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
