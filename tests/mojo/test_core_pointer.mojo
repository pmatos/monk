"""Tests of `pointer.mojo`: the port of the tests of funk's
`dialects/core/pointer.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_raises,
    assert_true,
)

from monk_ir.dialects.core.pointer import ptradd
from monk_ir.dialects.core.types import (
    MAX_MEMORY,
    float_type,
    int_type,
    ptr_type,
)
from monk_ir.effects import Effects
from monk_ir.ir.attr import Attr, Type
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def decode_error(spec: OpSpec, op: OpTypes) -> String:
    """Why `op` does not decode as `spec`, or the empty string when it
    does."""
    try:
        _ = spec.decode(spec.name, op)
    except e:
        return String(e)
    return ""


def decode(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) -> String:
    return decode_error(
        ptradd(), OpTypes(attrs.copy(), operands.copy(), results.copy())
    )


def test_a_pointer_and_an_integer_of_any_width_decode_in_every_memory() raises:
    var ns: List[UInt32] = [0, 0, 1, 7, MAX_MEMORY]
    var ws: List[UInt32] = [64, 1, 8, 128, 33]
    var spec = ptradd()
    for i in range(len(ns)):
        var op = OpTypes(
            List[Attr](), [ptr_type(ns[i]), int_type(ws[i])], [ptr_type(ns[i])]
        )
        assert_true(spec.decode(spec.name, op) == OpShape())


def test_every_other_shape_does_not_decode() raises:
    var p = ptr_type(0)
    var p1 = ptr_type(1)
    var i64 = int_type(64)
    var f32 = float_type(8, 23)
    var operands: List[List[Type]] = [
        [p.copy(), i64.copy()],
        [p1.copy(), i64.copy()],
        [p.copy(), i64.copy()],
        [i64.copy(), p.copy()],
        [i64.copy(), i64.copy()],
        [p.copy(), p.copy()],
        [p.copy(), f32.copy()],
        [p.copy()],
        [p.copy(), i64.copy(), i64.copy()],
        [p.copy(), i64.copy()],
        [p.copy(), i64.copy()],
    ]
    var results: List[List[Type]] = [
        [p1.copy()],
        [p.copy()],
        [i64.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [],
        [p.copy(), p.copy()],
    ]
    for i in range(len(operands)):
        var e = decode([], operands[i], results[i])
        assert_true(e.startswith("ptradd takes a pointer and an integer"), e)


def test_ptradd_takes_no_attributes() raises:
    var attrs: List[Attr] = [
        Attr.word("inbounds"),
        Attr.word("nuw"),
        Attr.int(1),
    ]
    for a in attrs:
        var e = decode([a.copy()], [ptr_type(0), int_type(64)], [ptr_type(0)])
        assert_equal(e, "ptradd takes no attributes")


def test_ptradd_is_pure() raises:
    var spec = ptradd()
    var op = OpTypes(List[Attr](), [ptr_type(0), int_type(64)], [ptr_type(0)])
    assert_equal(spec.effects(spec.name, op), Effects.pure())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
