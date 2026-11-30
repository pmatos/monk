"""Tests of `alloc_shape.mojo`: the port of the tests of funk's
`dialects/core/alloc_shape.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_raises,
    assert_true,
)

from monk_ir.dialects.core.alloc_shape import (
    Shape,
    check_shape_of,
    float_attr,
    shape,
    shape_types,
)
from monk_ir.dialects.core.types import CoreType
from monk_ir.ir.attr import Attr


def shape_error(p: Shape) -> String:
    """Why the shape breaks `alloca`'s rules, or the empty string."""
    try:
        check_shape_of("alloca", p)
    except e:
        return String(e)
    return ""


def element_case(attr: Attr, e: UInt32, m: UInt32) raises:
    var p = shape([attr.copy()]).value().copy()
    var el = p.element()
    assert_true(el and el.value() == CoreType.float(e, m), String(attr))
    assert_equal(shape_error(p), "", String(attr))
    assert_equal(len(shape_types(p)), 0, String(attr))


def test_every_valid_float_format_is_an_element() raises:
    element_case(Attr.word("f16"), 5, 10)
    element_case(Attr.word("bf16"), 8, 7)
    element_case(Attr.word("f32"), 8, 23)
    element_case(Attr.word("f64"), 11, 52)
    element_case(Attr.word("f128"), 15, 112)
    element_case(float_attr(2, 1), 2, 1)
    element_case(float_attr(8, 16_777_206), 8, 16_777_206)


def invalid_case(attr: Attr, shown: String) raises:
    var p = shape([attr.copy()]).value().copy()
    assert_false(Bool(p.element()), String(attr))
    assert_equal(
        shape_error(p),
        String("alloca allocates a valid float type, not ", shown),
        String(attr),
    )


def test_an_invalid_float_format_is_not() raises:
    invalid_case(float_attr(1, 1), "float(1, 1)")
    invalid_case(float_attr(2, 0), "float(2, 0)")
    invalid_case(float_attr(8, 16_777_207), "float(8, 16777207)")
    invalid_case(float_attr(Int128(1) << 40, 1), "float(1099511627776, 1)")
    assert_false(Bool(shape([float_attr(8, 23)])))
    assert_false(Bool(shape([float_attr(-1, 3)])))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
