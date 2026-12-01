"""Tests of the port of funk's `dialects/core/memcopy.rs`."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.core.memcopy import memcpy_access, memmove_access
from monk_ir.dialects.core.types import MAX_MEMORY, int_type, ptr_type
from monk_ir.effects import Effects, MemSet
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


def ops() -> List[Access]:
    """`memcpy` and `memmove`."""
    return [memcpy_access(), memmove_access()]


def test_every_ordering_width_and_memory_decodes() raises:
    var cases: List[Tuple[UInt32, UInt32]] = [
        (UInt32(0), UInt32(64)),
        (UInt32(1), UInt32(1)),
        (MAX_MEMORY, UInt32(128)),
        (UInt32(3), UInt32(8)),
    ]
    var all_ops = ops()
    for op in all_ops:
        for c in cases:
            var n = c[0]
            for o in orderings():
                var t = types(
                    [Attr.word(o)],
                    [ptr_type(n), ptr_type(n), int_type(c[1])],
                    List[Type](),
                )
                var at = String(op.name, " ", o, " ", n, " ", c[1])
                assert_true(op.decode(t) == OpShape(), at)


def test_other_shapes_do_not_decode() raises:
    var p = ptr_type(0)
    var q = ptr_type(1)
    var i64 = int_type(64)
    var ok: List[Attr] = [Attr.word("nonatomic")]
    var none = List[Type]()
    var all_ops = ops()
    for op in all_ops:
        var cases: List[OpTypes] = [
            types(List[Attr](), [p.copy(), p.copy(), i64.copy()], none),
            types(
                [Attr.word("relaxed")], [p.copy(), p.copy(), i64.copy()], none
            ),
            types(
                [Attr.word("nonatomic"), align(4)],
                [p.copy(), p.copy(), i64.copy()],
                none,
            ),
            types(ok, [p.copy(), q.copy(), i64.copy()], none),
            types(ok, [i64.copy(), p.copy(), i64.copy()], none),
            types(ok, [p.copy(), p.copy(), p.copy()], none),
            types(ok, [p.copy(), p.copy()], none),
            types(ok, [p.copy(), p.copy(), i64.copy()], [i64.copy()]),
        ]
        for i in range(len(cases)):
            assert_true(decode_fails(op, cases[i]), String(op.name, " ", i))


def test_validation_accepts_only_nonatomic() raises:
    var operands: List[Type] = [ptr_type(0), ptr_type(0), int_type(64)]
    var none = List[Type]()
    var all_ops = ops()
    for op in all_ops:
        assert_false(check_error(op, [Attr.word("nonatomic")], operands, none))
        var e = check_error(op, [Attr.word("seq_cst")], operands, none)
        assert_true(e, op.name)
        assert_true(
            e.value().startswith(String(op.name, " is nonatomic in M1")),
            e.value(),
        )


def test_it_reads_and_writes_its_memory_and_may_be_ub() raises:
    var all_ops = ops()
    for op in all_ops:
        for n in [UInt32(0), UInt32(1), UInt32(3)]:
            var t = types(
                [Attr.word("nonatomic")],
                [ptr_type(n), ptr_type(n), int_type(8)],
                List[Type](),
            )
            var want = Effects.pure()
            want.reads = MemSet.these([String(n)])
            want.writes = MemSet.these([String(n)])
            want.may_ub = True
            assert_equal(op.effects(t), want)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
