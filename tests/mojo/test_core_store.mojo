"""Tests of the port of funk's `dialects/core/store.rs`."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.core.store import effects, store_access
from monk_ir.dialects.core.types import (
    MAX_MEMORY,
    float_type,
    int_type,
    ptr_type,
)
from monk_ir.effects import Effects, MemSet
from monk_ir.dialects.core.access import Access
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.module import Item, NestedModule, SymbolTable
from monk_ir.registry.spec import OpContext, OpShape, OpTypes


def types(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) -> OpTypes:
    """The op used at `attrs`, `operands` and `results`."""
    return OpTypes(attrs.copy(), operands.copy(), results.copy())


def align(a: Int128) -> Attr:
    """The attribute `align(a)`."""
    return Attr.app("align", [Attr.int(a)])


def check(
    access: Access, attrs: List[Attr], operands: List[Type], results: List[Type]
) raises:
    """Decodes and then checks `access` with the attributes `attrs`, the
    operands `operands` and the results `results`."""
    var cx = OpContext(
        SymbolTable(List[Item](), List[NestedModule]()), "f", List[Type]()
    )
    var op = types(attrs, operands, results)
    _ = access.decode(op)
    access.check(cx, op)


def check_error(
    access: Access, attrs: List[Attr], operands: List[Type], results: List[Type]
) -> Optional[String]:
    """The error that `check` raises, or `None` when it raises none."""
    try:
        check(access, attrs, operands, results)
        return None
    except e:
        return String(e)


def decode_fails(access: Access, op: OpTypes) -> Bool:
    """Whether `access` does not decode `op`."""
    try:
        _ = access.decode(op)
        return False
    except:
        return True


def test_every_width_and_memory_decodes() raises:
    var cases: List[Tuple[UInt32, UInt32]] = [
        (UInt32(0), UInt32(32)),
        (UInt32(1), UInt32(1)),
        (MAX_MEMORY, UInt32(128)),
    ]
    var attr_sets: List[List[Attr]] = [
        [Attr.word("nonatomic")],
        [Attr.word("seq_cst"), align(4)],
    ]
    for c in cases:
        for attrs in attr_sets:
            var op = types(
                attrs, [int_type(c[1]), ptr_type(c[0])], List[Type]()
            )
            assert_true(
                store_access().decode(op) == OpShape(), String(len(attrs))
            )


def test_a_pointer_of_any_memory_stores_through_a_pointer_of_any_memory() raises:
    var cases: List[Tuple[UInt32, UInt32]] = [
        (UInt32(0), UInt32(0)),
        (UInt32(1), UInt32(0)),
        (UInt32(0), UInt32(1)),
        (MAX_MEMORY, UInt32(2)),
    ]
    for c in cases:
        var m = c[0]
        var n = c[1]
        var op = types(
            [Attr.word("nonatomic")], [ptr_type(m), ptr_type(n)], List[Type]()
        )
        var at = String(m, " ", n)
        assert_true(store_access().decode(op) == OpShape(), at)
        assert_equal(
            store_access().effects(op).writes, MemSet.these([String(n)]), at
        )


def test_a_float_of_any_format_stores_through_a_pointer_of_any_memory() raises:
    var cases: List[Tuple[UInt32, UInt32, UInt32]] = [
        (UInt32(0), UInt32(8), UInt32(23)),
        (UInt32(1), UInt32(11), UInt32(52)),
        (MAX_MEMORY, UInt32(2), UInt32(1)),
        (UInt32(3), UInt32(5), UInt32(10)),
    ]
    for c in cases:
        var n = c[0]
        var op = types(
            [Attr.word("nonatomic"), align(8)],
            [float_type(c[1], c[2]), ptr_type(n)],
            List[Type](),
        )
        var at = String(n, " ", c[1], " ", c[2])
        assert_true(store_access().decode(op) == OpShape(), at)
        assert_equal(
            store_access().effects(op), effects(MemSet.these([String(n)])), at
        )


def test_other_shapes_do_not_decode() raises:
    var p = ptr_type(0)
    var i32 = int_type(32)
    var f32 = float_type(8, 23)
    var ok: List[Attr] = [Attr.word("nonatomic")]
    var none = List[Type]()
    var a = store_access()
    assert_true(
        decode_fails(a, types(List[Attr](), [i32.copy(), p.copy()], none))
    )
    assert_true(decode_fails(a, types(ok, [p.copy(), i32.copy()], none)))
    assert_true(decode_fails(a, types(ok, [p.copy(), f32.copy()], none)))
    assert_true(decode_fails(a, types(ok, [i32.copy(), i32.copy()], none)))
    assert_true(decode_fails(a, types(ok, [p.copy()], none)))
    assert_true(
        decode_fails(a, types(ok, [i32.copy(), p.copy(), p.copy()], none))
    )
    assert_true(
        decode_fails(a, types(ok, [i32.copy(), p.copy()], [i32.copy()]))
    )


def test_validation_names_the_store() raises:
    var operands: List[Type] = [int_type(32), ptr_type(0)]
    var none = List[Type]()
    var a = store_access()
    assert_false(
        check_error(a, [Attr.word("nonatomic"), align(4)], operands, none)
    )
    var e = check_error(a, [Attr.word("release")], operands, none)
    assert_true(e)
    assert_true(e.value().startswith("store is nonatomic in M1"), e.value())
    assert_true(
        check_error(a, [Attr.word("nonatomic"), align(3)], operands, none)
    )


def test_store_writes_its_memory_and_may_be_ub() raises:
    for n in [UInt32(0), UInt32(1), UInt32(7)]:
        var op = types(
            [Attr.word("nonatomic")], [int_type(8), ptr_type(n)], List[Type]()
        )
        var want = Effects.pure()
        want.writes = MemSet.these([String(n)])
        want.may_ub = True
        assert_equal(store_access().effects(op), want)


def test_volatile_store_requires_an_observable_effect() raises:
    var attrs: List[Attr] = [
        Attr.word("nonatomic"),
        Attr.word("volatile"),
        align(4),
    ]
    for ty in [int_type(32), ptr_type(1), float_type(8, 23)]:
        var op = types(attrs, [ty.copy(), ptr_type(2)], List[Type]())
        _ = store_access().decode(op)
        var want = effects(MemSet.these(["2"]))
        want.observable = True
        assert_equal(store_access().effects(op), want)
        assert_true(
            check_error(
                store_access(),
                [Attr.word("acquire"), Attr.word("volatile")],
                op.operands,
                op.results,
            )
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
