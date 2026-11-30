"""Tests of the port of funk's `dialects/core/memset.rs`."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.core.memset import memset, memset_access
from monk_ir.dialects.core.types import (
    MAX_MEMORY,
    float_type,
    int_type,
    ptr_type,
)
from monk_ir.effects import Effects, MemSet as Memories
from monk_ir.registry.spec import OpSpec
from monk_ir.dialects.core.access import Access, orderings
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


def spec_decode_fails(spec: OpSpec, op: OpTypes) -> Bool:
    """Whether `spec` does not decode `op`."""
    try:
        _ = spec.decode(spec.name, op)
        return False
    except:
        return True


def test_every_ordering_width_and_memory_decodes() raises:
    var cases: List[Tuple[UInt32, UInt32, UInt32]] = [
        (UInt32(0), UInt32(8), UInt32(64)),
        (UInt32(1), UInt32(16), UInt32(1)),
        (MAX_MEMORY, UInt32(1), UInt32(128)),
        (UInt32(3), UInt32(32), UInt32(8)),
    ]
    var spec = memset()
    for c in cases:
        var n = c[0]
        var v = c[1]
        var w = c[2]
        for o in orderings():
            var t = types(
                [Attr.word(o)],
                [ptr_type(n), int_type(v), int_type(w)],
                List[Type](),
            )
            var at = String(o, " ", n, " ", v, " ", w)
            assert_true(spec.decode(spec.name, t) == OpShape(), at)
            var widths = spec.unit_widths(spec.name, t)
            assert_equal(len(widths), 1, at)
            assert_equal(widths[0][0], n, at)
            assert_equal(widths[0][1], v, at)


def test_other_shapes_do_not_decode() raises:
    var p = ptr_type(0)
    var i8 = int_type(8)
    var i64 = int_type(64)
    var ok: List[Attr] = [Attr.word("nonatomic")]
    var none = List[Type]()
    var cases: List[OpTypes] = [
        types(List[Attr](), [p.copy(), i8.copy(), i64.copy()], none),
        types([Attr.word("relaxed")], [p.copy(), i8.copy(), i64.copy()], none),
        types(
            [Attr.word("nonatomic"), align(4)],
            [p.copy(), i8.copy(), i64.copy()],
            none,
        ),
        types(ok, [p.copy(), p.copy(), i64.copy()], none),
        types(ok, [i64.copy(), i8.copy(), i64.copy()], none),
        types(ok, [p.copy(), float_type(8, 23), i64.copy()], none),
        types(ok, [p.copy(), i8.copy()], none),
        types(ok, [p.copy(), i8.copy(), i64.copy()], [i64.copy()]),
    ]
    var spec = memset()
    for i in range(len(cases)):
        assert_true(spec_decode_fails(spec, cases[i]), String(i))


def test_validation_accepts_only_nonatomic() raises:
    var operands: List[Type] = [ptr_type(0), int_type(8), int_type(64)]
    var none = List[Type]()
    var a = memset_access()
    assert_false(check_error(a, [Attr.word("nonatomic")], operands, none))
    var e = check_error(a, [Attr.word("seq_cst")], operands, none)
    assert_true(e)
    assert_true(e.value().startswith("memset is nonatomic in M1"), e.value())


def test_it_writes_its_memory_and_may_be_ub() raises:
    var spec = memset()
    for n in [UInt32(0), UInt32(1), UInt32(3)]:
        var t = types(
            [Attr.word("nonatomic")],
            [ptr_type(n), int_type(16), int_type(8)],
            List[Type](),
        )
        var want = Effects.pure()
        want.writes = Memories.these([String(n)])
        want.may_ub = True
        assert_equal(spec.effects(spec.name, t), want)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
