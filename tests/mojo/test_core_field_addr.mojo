"""Tests of `field_addr.mojo`: the port of the tests of funk's
`dialects/core/field_addr.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_raises,
    assert_true,
)

from monk_ir.dialects.core.field_addr import fieldaddr
from monk_ir.dialects.core.types import float_type, int_type, ptr_type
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
        fieldaddr(), OpTypes(attrs.copy(), operands.copy(), results.copy())
    )


def pair() -> List[Attr]:
    return [Attr.sym("pair"), Attr.int(1)]


def test_a_pointer_and_an_optional_index_decode_in_every_memory() raises:
    for n in [UInt32(0), UInt32(1), UInt32(7)]:
        assert_equal(decode(pair(), [ptr_type(n)], [ptr_type(n)]), "")
        for w in [UInt32(1), UInt32(8), UInt32(64), UInt32(128)]:
            assert_equal(
                decode(pair(), [ptr_type(n), int_type(w)], [ptr_type(n)]), ""
            )


def test_every_other_shape_does_not_decode() raises:
    var p = ptr_type(0)
    var p1 = ptr_type(1)
    var i64 = int_type(64)
    var f32 = float_type(8, 23)
    var operands: List[List[Type]] = [
        [p.copy()],
        [p.copy()],
        [i64.copy()],
        [p.copy(), f32.copy()],
        [p.copy(), p.copy()],
        [p.copy(), i64.copy(), i64.copy()],
        [],
        [p.copy()],
    ]
    var results: List[List[Type]] = [
        [p1.copy()],
        [i64.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [],
    ]
    for i in range(len(operands)):
        var e = decode(pair(), operands[i], results[i])
        assert_true(e.startswith("fieldaddr takes a pointer"), e)


def test_the_attributes_are_a_symbol_and_a_field_number() raises:
    var p: List[Type] = [ptr_type(0)]
    var attrs: List[List[Attr]] = [
        [],
        [Attr.sym("pair")],
        [Attr.int(1), Attr.sym("pair")],
        [Attr.sym("pair"), Attr.int(-1)],
        [Attr.sym("pair"), Attr.int(1), Attr.int(2)],
        [Attr.word("pair"), Attr.int(1)],
    ]
    for i in range(len(attrs)):
        var e = decode(attrs[i], p, p)
        assert_true(e.startswith("fieldaddr takes two attributes"), e)


def test_fieldaddr_is_pure() raises:
    var spec = fieldaddr()
    var op = OpTypes(pair(), [ptr_type(0)], [ptr_type(0)])
    assert_equal(spec.effects(spec.name, op), Effects.pure())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
