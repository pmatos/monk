"""A runnable pair of integer and pointer stack allocations for #47."""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.draw import Widths, width
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Op
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func

comptime MEMORY_FUNCTION = "memory.stack"


def stack_slots(
    mut rng: Rng,
    mut entry: Block,
    loc: LocRef,
    element: Type,
    units: UInt32,
    base: String,
    last: String,
):
    """Allocate two to five elements and take the addresses of the first and last.
    """
    var index = 1 + rng.below(4)
    entry.ops.append(
        Op("alloca", loc)
        .attr(Attr.word("stack"))
        .attr(Attr.word(element.name))
        .attr(Attr.int(Int128(index + 1)))
        .result(base, ptr_type(0))
    )
    var offset = String(last, "_offset")
    entry.ops.append(
        Op("const", loc)
        .attr(Attr.int(Int128(index) * Int128(units)))
        .result(offset, int_type(64))
    )
    entry.ops.append(
        Op("ptradd", loc)
        .operand(base)
        .operand(offset)
        .result(last, ptr_type(0))
    )


def store(loc: LocRef, value: String, address: String) -> Op:
    """Store the value at the given address at its natural alignment."""
    return (
        Op("store", loc)
        .attr(Attr.word("nonatomic"))
        .operand(value)
        .operand(address)
    )


def load(loc: LocRef, address: String, result: String, ty: Type) -> Op:
    """Load a value of the given type at its natural alignment."""
    return (
        Op("load", loc)
        .attr(Attr.word("nonatomic"))
        .operand(address)
        .result(result, ty.copy())
    )


def function(mut rng: Rng, loc: LocRef) -> Func:
    """Return two distinct integers by following the pointers in a stack array.
    """
    var w = width(rng, Widths.BACKEND)
    var ty = int_type(w)
    var layout = MemLayout.default()
    var entry = Block("entry")
    stack_slots(rng, entry, loc, ty, layout.bits_units(w), "first", "last")
    stack_slots(
        rng, entry, loc, ptr_type(0), layout.pointer_units(), "slots", "end"
    )

    # Flipping one bit distinguishes the values even at i1. If ptradd
    # aliases the two slots, the pair of loads cannot both be correct.
    var one = Attr.word("true") if w == 1 else Attr.int(1)
    entry.ops.append(Op("const", loc).attr(one^).result("one", ty.copy()))
    entry.ops.append(
        Op("xor", loc).operand("x").operand("one").result("y", ty.copy())
    )
    entry.ops.append(store(loc, "x", "first"))
    entry.ops.append(store(loc, "y", "last"))

    var reverse = rng.one_in(2)
    entry.ops.append(store(loc, "last" if reverse else "first", "slots"))
    entry.ops.append(store(loc, "first" if reverse else "last", "end"))
    entry.ops.append(load(loc, "slots", "p", ptr_type(0)))
    entry.ops.append(load(loc, "end", "q", ptr_type(0)))
    entry.ops.append(load(loc, "p", "a", ty))
    entry.ops.append(load(loc, "q", "b", ty))
    entry.ops.append(Op("ret", loc).operand("a").operand("b"))
    return (
        Func(MEMORY_FUNCTION)
        .param("x", ty.copy())
        .result(ty.copy())
        .result(ty^)
        .block(entry^)
    )
