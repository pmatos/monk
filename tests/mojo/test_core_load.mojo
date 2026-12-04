"""Tests of the port of funk's `dialects/core/load.rs`."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.core.load import effects, load_access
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
        [Attr.word("acq_rel"), align(4)],
    ]
    for c in cases:
        for attrs in attr_sets:
            var op = types(attrs, [ptr_type(c[0])], [int_type(c[1])])
            assert_true(
                load_access().decode(op) == OpShape(), String(len(attrs))
            )


def test_a_pointer_of_any_memory_loads_through_a_pointer_of_any_memory() raises:
    var cases: List[Tuple[UInt32, UInt32]] = [
        (UInt32(0), UInt32(0)),
        (UInt32(1), UInt32(0)),
        (UInt32(0), UInt32(1)),
        (MAX_MEMORY, UInt32(2)),
    ]
    for c in cases:
        var n = c[0]
        var m = c[1]
        var op = types([Attr.word("nonatomic")], [ptr_type(n)], [ptr_type(m)])
        var at = String(n, " ", m)
        assert_true(load_access().decode(op) == OpShape(), at)
        assert_equal(
            load_access().effects(op).reads, MemSet.these([String(n)]), at
        )


def test_a_float_of_any_format_loads_through_a_pointer_of_any_memory() raises:
    var cases: List[Tuple[UInt32, UInt32, UInt32]] = [
        (UInt32(0), UInt32(8), UInt32(23)),
        (UInt32(1), UInt32(11), UInt32(52)),
        (MAX_MEMORY, UInt32(2), UInt32(1)),
        (UInt32(3), UInt32(15), UInt32(112)),
    ]
    for c in cases:
        var n = c[0]
        var op = types(
            [Attr.word("nonatomic"), align(2)],
            [ptr_type(n)],
            [float_type(c[1], c[2])],
        )
        var at = String(n, " ", c[1], " ", c[2])
        assert_true(load_access().decode(op) == OpShape(), at)
        assert_equal(
            load_access().effects(op), effects(MemSet.these([String(n)])), at
        )


def test_other_shapes_do_not_decode() raises:
    var p = ptr_type(0)
    var i32 = int_type(32)
    var f32 = float_type(8, 23)
    var ok: List[Attr] = [Attr.word("nonatomic")]
    var a = load_access()
    assert_true(decode_fails(a, types(List[Attr](), [p.copy()], [i32.copy()])))
    assert_true(decode_fails(a, types(ok, [f32.copy()], [f32.copy()])))
    assert_true(decode_fails(a, types(ok, [i32.copy()], [i32.copy()])))
    assert_true(decode_fails(a, types(ok, [p.copy(), p.copy()], [i32.copy()])))
    assert_true(decode_fails(a, types(ok, List[Type](), [i32.copy()])))
    assert_true(decode_fails(a, types(ok, [p.copy()], List[Type]())))


def test_validation_names_the_load() raises:
    var operands: List[Type] = [ptr_type(0)]
    var results: List[Type] = [int_type(32)]
    var a = load_access()
    assert_false(
        check_error(a, [Attr.word("nonatomic"), align(4)], operands, results)
    )
    var e = check_error(a, [Attr.word("acquire")], operands, results)
    assert_true(e)
    assert_true(e.value().startswith("load is nonatomic in M1"), e.value())
    assert_true(
        check_error(a, [Attr.word("nonatomic"), align(3)], operands, results)
    )


def test_load_reads_its_memory_and_may_be_ub_or_poison() raises:
    for n in [UInt32(0), UInt32(1), UInt32(7)]:
        var op = types([Attr.word("nonatomic")], [ptr_type(n)], [int_type(8)])
        var want = Effects.pure()
        want.reads = MemSet.these([String(n)])
        want.may_ub = True
        want.may_poison = True
        assert_equal(load_access().effects(op), want)


def test_volatile_load_requires_an_observable_effect() raises:
    var attrs: List[Attr] = [
        Attr.word("nonatomic"),
        Attr.word("volatile"),
        align(4),
    ]
    for ty in [int_type(32), ptr_type(1), float_type(8, 23)]:
        var op = types(attrs, [ptr_type(2)], [ty.copy()])
        _ = load_access().decode(op)
        var want = effects(MemSet.these(["2"]))
        want.observable = True
        assert_equal(load_access().effects(op), want)
        assert_true(
            check_error(
                load_access(),
                [Attr.word("acquire"), Attr.word("volatile")],
                op.operands,
                op.results,
            )
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
