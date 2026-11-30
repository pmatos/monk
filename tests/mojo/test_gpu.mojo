"""Tests of `gpu.mojo`: the port of the tests of funk's `dialects/gpu.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_raises,
    assert_true,
)

from monk_ir.dialects.core.alloc_shape import float_attr
from monk_ir.dialects.core.types import core_types, int_type, ptr_type
from monk_ir.dialects.in_tree import in_tree
from monk_ir.dialects.gpu import dialect, dimensions, query, work_group_alloca
from monk_ir.effects import MemSet
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.module import Item, NestedModule, SymbolTable
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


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
        query("gpu.work_item_id"),
        OpTypes(attrs.copy(), operands.copy(), results.copy()),
    )


def test_each_dimension_decodes_at_any_integer_width() raises:
    var spec = query("gpu.work_item_id")
    for d in dimensions():
        for w in [UInt32(1), UInt32(32), UInt32(64)]:
            var op = OpTypes([Attr.word(d)], List[Type](), [int_type(w)])
            assert_true(spec.decode(spec.name, op) == OpShape())


def test_every_other_shape_does_not_decode() raises:
    var i32 = int_type(32)
    var x = Attr.word("gpu.x")
    var attrs: List[List[Attr]] = [
        [],
        [Attr.word("gpu.w")],
        [Attr.word("x")],
        [x.copy(), x.copy()],
        [x.copy()],
        [x.copy()],
        [x.copy()],
        [x.copy()],
    ]
    var operands: List[List[Type]] = [[], [], [], [], [i32.copy()], [], [], []]
    var results: List[List[Type]] = [
        [i32.copy()],
        [i32.copy()],
        [i32.copy()],
        [i32.copy()],
        [i32.copy()],
        [],
        [ptr_type(0)],
        [i32.copy(), i32.copy()],
    ]
    for i in range(len(attrs)):
        assert_true(decode(attrs[i], operands[i], results[i]) != "", String(i))


def work_group_error(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) -> String:
    """Why the work-group allocation does not decode or validate, or the
    empty string."""
    var op = OpTypes(attrs.copy(), operands.copy(), results.copy())
    var symbols = SymbolTable(List[Item](), List[NestedModule]())
    var cx = OpContext(symbols^, "k", List[Type]())
    var spec = work_group_alloca()
    try:
        _ = spec.decode(spec.name, op)
        spec.check(spec.name, cx, op)
    except e:
        return String(e)
    return ""


def align(a: Int128) -> Attr:
    return Attr.app("align", [Attr.int(a)])


def test_a_work_group_allocation_is_written_as_alloca_without_its_kind() raises:
    var p3: List[Type] = [ptr_type(3)]
    var accepted: List[List[Attr]] = [
        [Attr.word("i32")],
        [Attr.word("i32"), Attr.int(64)],
        [Attr.word("ptr"), align(8)],
        [Attr.word("f32"), Attr.int(64)],
        [Attr.word("f16"), align(2)],
        [float_attr(2, 1)],
    ]
    for i in range(len(accepted)):
        assert_equal(work_group_error(accepted[i], [], p3), "", String(i))
    var attrs: List[List[Attr]] = [
        [Attr.word("global"), Attr.word("i32")],
        [Attr.word("i32"), Attr.int(1)],
        [],
        [Attr.word("i32")],
        [Attr.word("i32")],
        [Attr.word("i32"), Attr.int(0)],
        [Attr.word("i32"), align(3)],
    ]
    var operands: List[List[Type]] = [[], [], [], [int_type(32)], [], [], []]
    var results: List[List[Type]] = [
        p3.copy(),
        p3.copy(),
        p3.copy(),
        p3.copy(),
        [int_type(32)],
        p3.copy(),
        p3.copy(),
    ]
    for i in range(len(attrs)):
        assert_true(
            work_group_error(attrs[i], operands[i], results[i]) != "", String(i)
        )
    assert_equal(
        work_group_error([float_attr(1, 1)], [], p3),
        "gpu.work_group_alloca allocates a valid float type, not float(1, 1)",
    )


def test_a_work_group_allocation_allocates_in_its_memory() raises:
    var attrs: List[Attr] = [Attr.app("ptr", [Attr.int(5)])]
    var op = OpTypes(attrs.copy(), List[Type](), [ptr_type(3)])
    var spec = work_group_alloca()
    assert_equal(spec.effects(spec.name, op).allocates, MemSet.these(["3"]))
    assert_true(spec.attr_types(spec.name, attrs) == [ptr_type(5)])


def test_the_dialect_registers_beside_the_core() raises:
    _ = in_tree()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
