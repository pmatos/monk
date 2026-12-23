"""The rule of a proper tail call classifies an aggregate that passes by
value as the x86-64 backend does (`monk_ir.dialects.core.tail_call_places`,
the port of `lean/Koan/Core/TailCallAggregates.lean`): each layout below,
as an argument and as a result, gets the classes that
`monk_x86_64.abi.aggregate.classify` gives it, and a layout that the
backend refuses is one that the rule cannot classify. The placement of
aggregates among other arguments takes the stack bytes that
`monk_x86_64.abi.layout.place` gives them."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.tail_call_places import (
    ByValue,
    Place,
    classify,
)
from monk_ir.dialects.core.types import float_type, int_type, ptr_type
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Type
from monk_ir.ir.layout import LITTLE, MemLayout
from monk_ir.registry.spec import MemEntries
from monk_x86_64.abi import aggregate as native
from monk_x86_64.abi.layout import ByValue as NativeByValue
from monk_x86_64.abi.layout import Shape, place
from monk_x86_64.width import Class


def i(w: UInt32) -> Type:
    """`iW`."""
    return int_type(w)


def f(e: UInt32, m: UInt32) -> Type:
    """`float(e, m)`."""
    return float_type(e, m)


def one(var a: Aggregate, t: Type, at: UInt64) -> Aggregate:
    """`a` with a field of one `t` at `at`."""
    return a^.field(at, t.copy(), None)


def rep(var a: Aggregate, t: Type, at: UInt64, n: UInt64) -> Aggregate:
    """`a` with a repeated field of `n` elements of `t` at `at`."""
    return a^.field(at, t.copy(), n)


def entries() -> MemEntries:
    """Memory 0 of bytes and 64-bit pointers, and memory 1 of 16-bit
    units."""
    return MemEntries(
        [MemLayout.default(), MemLayout(1, 16, 64, LITTLE, None, False)]
    )


def layouts() -> List[Aggregate]:
    """The layouts of `test_x86_64_abi_aggregate.mojo`, and more."""
    var out = List[Aggregate]()
    out.append(one(one(Aggregate("fi", 0, 8, 4), f(8, 23), 0), i(32), 4))
    out.append(one(one(Aggregate("dl", 0, 16, 8), f(11, 52), 0), i(64), 8))
    out.append(
        one(one(Aggregate("ld", 0, 16, 8), ptr_type(0), 0), f(11, 52), 8)
    )
    out.append(rep(Aggregate("three", 0, 24, 8), i(64), 0, 3))
    out.append(rep(Aggregate("floats", 0, 20, 4), f(8, 23), 0, 5))
    out.append(rep(Aggregate("f3", 0, 12, 4), f(8, 23), 0, 3))
    out.append(one(rep(Aggregate("h4", 0, 12, 4), f(5, 10), 0, 4), i(32), 8))
    out.append(rep(Aggregate("bf", 0, 4, 2), f(8, 7), 0, 2))
    out.append(one(Aggregate("q", 0, 16, 16), f(15, 112), 0))
    out.append(one(Aggregate("x87", 0, 16, 16), f(15, 64), 0))
    out.append(one(one(Aggregate("x87i", 0, 16, 16), f(15, 64), 0), i(16), 10))
    out.append(one(Aggregate("pad", 0, 16, 16), i(64), 0))
    out.append(rep(Aggregate("c12", 0, 12, 1), i(8), 0, 12))
    out.append(one(Aggregate("w", 0, 16, 16), i(128), 0))
    out.append(rep(Aggregate("i24s", 0, 16, 4), i(24), 0, 4))
    out.append(rep(Aggregate("fp8", 0, 2, 1), f(4, 3), 0, 2))
    out.append(
        one(
            one(one(Aggregate("fsf", 0, 12, 4), f(8, 23), 0), i(16), 4),
            f(8, 23),
            8,
        )
    )
    out.append(Aggregate("empty", 0, 0, 1))
    out.append(rep(one(Aggregate("flex", 0, 4, 4), i(32), 0), i(8), 4, 0))
    out.append(
        one(one(Aggregate("pd", 0, 16, 8), ptr_type(0), 0), f(11, 52), 8)
    )
    out.append(one(Aggregate("w16", 1, 2, 1), i(16), 0))
    return out^


def agree(a: Aggregate, result: Bool) raises:
    """Fails unless the rule classifies `a` as the backend does."""
    var mine = classify(a, entries(), result)
    var theirs: Optional[native.Classes] = None
    try:
        theirs = native.classify(a, entries(), result)
    except:
        pass
    assert_equal(Bool(mine), Bool(theirs), String(a.name, ": classified"))
    if not mine:
        return
    var m = mine.value().copy()
    var t = theirs.value().copy()
    assert_equal(m.in_memory, t.memory, String(a.name, ": in memory"))
    assert_equal(len(m.words), len(t.words), String(a.name, ": eightbytes"))
    for k in range(len(m.words)):
        assert_equal(m.words[k], t.words[k].id, String(a.name, ": class"))


def test_the_rule_classifies_each_layout_as_the_backend_does() raises:
    for a in layouts():
        agree(a, False)
        agree(a, True)


def native_of(b: ByValue) -> NativeByValue:
    """The backend's form of the rule's classes."""
    var ws = List[native.Word]()
    for w in b.words:
        ws.append(native.Word(w))
    return NativeByValue(
        native.Classes(b.in_memory, ws^), Int(b.size), Int(b.align)
    )


def test_aggregates_take_the_stack_bytes_that_the_backend_gives() raises:
    """Five integers, then each layout as an argument, then a float, as
    the backend places them, padded to the stack area's alignment."""
    for a in layouts():
        var b = classify(a, entries(), False)
        if not b:
            continue
        var p = Place.of_hidden(True)
        var shapes = List[Shape]()
        shapes.append(Shape.scalar(Class.Int))
        for _ in range(5):
            p = p.next(i(64))
            shapes.append(Shape.scalar(Class.Int))
        p = p.next_by_value(b.value())
        shapes.append(Shape.aggregate(native_of(b.value())))
        p = p.next(f(11, 52))
        shapes.append(Shape.scalar(Class.Sse))
        assert_equal(Int(p.bytes()), place(shapes).stack, a.name)


def test_an_aligned_aggregate_on_the_stack_aligns_the_area() raises:
    """A 32-byte layout aligned to 32 after one stack eightbyte starts at
    32 and pads the area to 64."""
    var big = rep(Aggregate("big32", 0, 32, 32), i(64), 0, 4)
    var b = classify(big, entries(), False)
    assert_true(Bool(b) and b.value().in_memory)
    var p = Place.of_hidden(False)
    for _ in range(7):
        p = p.next(i(64))
    p = p.next_by_value(b.value())
    assert_equal(Int(p.stack), 64)
    assert_equal(Int(p.bytes()), 64)
    assert_equal(Int(p.align), 32)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
