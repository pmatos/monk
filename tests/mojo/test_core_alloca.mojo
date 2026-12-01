"""Tests of `alloca.mojo`: the port of the tests of funk's
`dialects/core/alloca.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_raises,
    assert_true,
)

from monk_ir.dialects.core.align import check_align
from monk_ir.dialects.core.alloc_shape import float_attr
from monk_ir.dialects.core.alloca import alloca, allocation
from monk_ir.dialects.core.types import MAX_MEMORY, CoreType, int_type, ptr_type
from monk_ir.effects import Effects, MemSet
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


def types(attrs: List[Attr], results: List[Type]) -> OpTypes:
    return OpTypes(attrs.copy(), List[Type](), results.copy())


def word(w: String) -> Attr:
    return Attr.word(w)


def align(a: Int128) -> Attr:
    return Attr.app("align", [Attr.int(a)])


def ptr_attr(n: Int128) -> Attr:
    return Attr.app("ptr", [Attr.int(n)])


def check(attrs: List[Attr]) raises:
    var symbols = SymbolTable(List[Item](), List[NestedModule]())
    var cx = OpContext(symbols^, "f", List[Type]())
    var op = types(attrs, [ptr_type(0)])
    var spec = alloca()
    _ = spec.decode(spec.name, op)
    spec.check(spec.name, cx, op)


def check_error(attrs: List[Attr]) -> String:
    try:
        check(attrs)
    except e:
        return String(e)
    return ""


def test_a_valid_allocation_gives_its_element_count_and_alignment() raises:
    var a = (
        allocation([word("stack"), word("i32"), Attr.int(4), align(8)])
        .value()
        .copy()
    )
    assert_true(a.element == CoreType.int(32))
    assert_equal(a.count.value().text, "4")
    assert_equal(a.align.value(), 8)
    var p = allocation([word("stack"), ptr_attr(1)]).value().copy()
    assert_true(p.element == CoreType.ptr(1))
    assert_false(Bool(p.count))
    assert_false(Bool(p.align))
    assert_true(
        allocation([word("stack"), word("ptr")]).value().element
        == CoreType.ptr(0)
    )
    var f = allocation([word("stack"), word("f64"), Attr.int(2)]).value().copy()
    assert_true(f.element == CoreType.float(11, 52))
    assert_equal(f.count.value().text, "2")
    var bads: List[List[Attr]] = [
        [word("stack"), float_attr(1, 3)],
        [word("stack"), word("i0")],
        [word("stack")],
        [word("heap"), word("i32")],
        [word("stack"), word("i32"), align(3)],
    ]
    for bad in bads:
        assert_false(Bool(allocation(bad)), String(len(bad)))


def test_the_rulings_examples_decode_and_validate() raises:
    var cases: List[List[Attr]] = [
        [word("stack"), word("i32")],
        [word("stack"), word("i32"), Attr.int(4)],
        [word("stack"), word("i8"), Attr.int(12), align(4)],
        [word("stack"), word("i64"), align(1)],
    ]
    var memories: List[UInt32] = [0, 0, 1, 7]
    var spec = alloca()
    for i in range(len(cases)):
        var s = spec.decode(spec.name, types(cases[i], [ptr_type(memories[i])]))
        assert_true(s == OpShape())
    check([word("stack"), word("i8"), Attr.int(12), align(4)])


def test_other_shapes_do_not_decode() raises:
    var i32 = int_type(32)
    var p = ptr_type(0)
    var ok: List[Attr] = [word("stack"), word("i32")]
    var attrs: List[List[Attr]] = [
        ok.copy(),
        ok.copy(),
        ok.copy(),
        [word("frame"), word("i32")],
        [word("stack")],
        [word("stack"), word("i32"), Attr.int(1)],
        [word("stack"), word("i32"), Attr.int(-2)],
        [word("stack"), word("i032")],
        [word("stack"), word("i32"), align(-4)],
        [word("stack"), word("i32"), align(4), Attr.int(2)],
        [word("stack"), Attr.int(4)],
    ]
    var operands: List[List[Type]] = [
        [],
        [i32.copy()],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
    ]
    var results: List[List[Type]] = [
        [i32.copy()],
        [p.copy()],
        [p.copy(), p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
        [p.copy()],
    ]
    var spec = alloca()
    for i in range(len(attrs)):
        var op = OpTypes(attrs[i].copy(), operands[i].copy(), results[i].copy())
        assert_true(decode_error(spec, op) != "", String(i))


def test_validation_rejects_what_m1_does_not_allow() raises:
    var rejected: List[List[Attr]] = [
        [word("heap"), word("i32")],
        [word("global"), word("i32")],
        [word("stack"), word("i32"), Attr.int(0)],
        [word("stack"), word("i32"), align(3)],
        [word("stack"), word("i32"), align(0)],
        [word("stack"), word("i32"), align((Int128(1) << 64) + 2)],
        [word("stack"), word("i32"), align(Int128(1) << 24)],
        [word("stack"), word("i0")],
        [word("stack"), word("i16777216")],
        [word("stack"), float_attr(1, 23)],
        [word("stack"), float_attr(2, 0)],
        [word("stack"), ptr_attr(Int128(1) << 24)],
    ]
    for i in range(len(rejected)):
        assert_true(check_error(rejected[i]) != "", String(i))
    var accepted: List[List[Attr]] = [
        [word("stack"), word("f32")],
        [word("stack"), word("bf16"), Attr.int(3), align(8)],
        [word("stack"), float_attr(2, 1)],
        [word("stack"), word("i32"), Attr.int(Int128(1) << 40)],
        [word("stack"), word("i32"), Attr.int(Int128(1) << 100)],
        [word("stack"), word("i32"), align(Int128(1) << 23)],
        [word("stack"), word("i16777215"), align(1)],
        [word("stack"), word("ptr")],
        [word("stack"), ptr_attr(1), Attr.int(3), align(2)],
        [word("stack"), ptr_attr(Int128(MAX_MEMORY))],
    ]
    for i in range(len(accepted)):
        assert_equal(check_error(accepted[i]), "", String(i))


def align_error(a: String) -> String:
    try:
        check_align("alloca", a)
    except e:
        return String(e)
    return ""


def test_alignments_are_powers_of_two_up_to_the_layouts_limit() raises:
    for a in ["1", "2", "1024", "8388608"]:
        assert_equal(align_error(a), "", a)
    for a in ["0", "3", "12", "16777215"]:
        assert_equal(
            align_error(a),
            String("alloca aligns to a power of two of units, not ", a),
            a,
        )
    for a in ["16777216", "4294967296", "1180591620717411303424"]:
        assert_equal(
            align_error(a),
            String(
                "alloca aligns to at most 16777215 units, as the data layout",
                " does, not ",
                a,
            ),
            a,
        )


def test_a_pointer_element_names_its_memory() raises:
    var spec = alloca()
    var t = spec.attr_types(
        spec.name, [word("stack"), word("ptr"), Attr.int(2)]
    )
    assert_true(t == [ptr_type(0)])
    t = spec.attr_types(spec.name, [word("stack"), ptr_attr(5), align(8)])
    assert_true(t == [ptr_type(5)])
    var none: List[List[Attr]] = [
        [word("stack"), word("i32")],
        [word("stack"), word("f32")],
        [word("stack"), ptr_attr(Int128(1) << 24)],
        [word("stack")],
    ]
    for i in range(len(none)):
        assert_equal(len(spec.attr_types(spec.name, none[i])), 0, String(i))


def test_alloca_allocates_in_its_memory() raises:
    var spec = alloca()
    for n in [UInt32(0), UInt32(1), UInt32(7)]:
        var e = spec.effects(
            spec.name, types([word("stack"), word("i32")], [ptr_type(n)])
        )
        var expected = Effects.pure()
        expected.allocates = MemSet.these([String(n)])
        assert_equal(e, expected)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
