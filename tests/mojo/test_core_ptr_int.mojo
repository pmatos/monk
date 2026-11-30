"""Tests of `ptr_int.mojo`: the port of the tests of funk's
`dialects/core/ptr_int.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_raises,
    assert_true,
)

from monk_ir.dialects.core.ptr_int import ptr_expose, ptr_from_int
from monk_ir.dialects.core.types import (
    MAX_MEMORY,
    float_type,
    int_type,
    ptr_type,
)
from monk_ir.effects import Effects, MemSet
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


def types(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) -> OpTypes:
    return OpTypes(attrs.copy(), operands.copy(), results.copy())


def widths_are(spec: OpSpec, t: OpTypes, n: UInt32, w: UInt32) raises:
    var got = spec.addr_widths(spec.name, t)
    assert_equal(len(got), 1)
    assert_equal(got[0][0], n)
    assert_equal(got[0][1], w)


def test_a_pointer_and_an_integer_of_any_width_decode_in_every_memory() raises:
    var expose = ptr_expose()
    var from_int = ptr_from_int()
    var ns: List[UInt32] = [0, 0, 1, MAX_MEMORY]
    var ws: List[UInt32] = [64, 1, 32, 128]
    for i in range(len(ns)):
        var p: List[Type] = [ptr_type(ns[i])]
        var n: List[Type] = [int_type(ws[i])]
        var t = types([], p, n)
        assert_true(expose.decode(expose.name, t) == OpShape())
        widths_are(expose, t, ns[i], ws[i])
        t = types([], n, p)
        assert_true(from_int.decode(from_int.name, t) == OpShape())
        widths_are(from_int, t, ns[i], ws[i])


def test_every_other_shape_does_not_decode() raises:
    var p = ptr_type(0)
    var i64 = int_type(64)
    var f32 = float_type(8, 23)
    var attrs: List[List[Attr]] = [[Attr.word("nonatomic")], [], [], [], [], []]
    var operands: List[List[Type]] = [
        [p.copy()],
        [p.copy()],
        [i64.copy()],
        [p.copy(), i64.copy()],
        [p.copy()],
        [f32.copy()],
    ]
    var results: List[List[Type]] = [
        [i64.copy()],
        [p.copy()],
        [i64.copy()],
        [i64.copy()],
        [],
        [i64.copy()],
    ]
    var expose = ptr_expose()
    var from_int = ptr_from_int()
    for i in range(len(attrs)):
        var t = types(attrs[i], operands[i], results[i])
        assert_true(decode_error(expose, t) != "", String(i))
        t = types(attrs[i], results[i], operands[i])
        assert_true(decode_error(from_int, t) != "", String(i))


def test_each_reads_and_allocates_in_its_memory() raises:
    var expose = ptr_expose()
    var from_int = ptr_from_int()
    for n in [UInt32(0), UInt32(1), UInt32(3)]:
        var p: List[Type] = [ptr_type(n)]
        var i: List[Type] = [int_type(32)]
        var memory = MemSet.these([String(n)])
        var expected = Effects.pure()
        expected.reads = memory.copy()
        expected.allocates = memory.copy()
        expected.may_ub = True
        assert_equal(expose.effects(expose.name, types([], p, i)), expected)
        expected.may_ub = False
        assert_equal(from_int.effects(from_int.name, types([], i, p)), expected)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
