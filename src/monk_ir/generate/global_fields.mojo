"""Runnable global initializers and repeated aggregate fields for #47."""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.memory import load, store
from monk_ir.generate.program import Expect, Run, SAFE_FUEL
from monk_ir.generate.rng import Rng
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.globals import EXPORTED, AddrPiece, Global, InitPiece
from monk_ir.ir.int import Integer
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Item, Module

comptime RECORD = "global.record"
comptime LINK = "global.link"
comptime LAYOUT = "global.layout"
comptime FUNCTION = "global.field"


def add(mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef):
    """Read an initialized field through a relocation, then change it through
    the layout and read it back through an independently computed byte offset.
    """
    var stride = UInt64(1) << rng.below(4)
    var ty = int_type(UInt32(8 * stride))
    var count = 2 + rng.below(4)
    var prefix = (1 + rng.below(3)) * stride
    var addend = (1 + rng.below(2)) * stride
    var index = 1 + rng.below(count - 1)
    var size = prefix + count * stride
    var layout = (
        Aggregate(LAYOUT, 0, size, stride)
        .field(0, int_type(8), None)
        .field(prefix, ty.copy(), count)
    )
    module.items.append(Item.aggregate(layout^))

    var data = Global(RECORD, 0, addend + size, stride)
    if rng.one_in(2):
        data.linkage = EXPORTED
    var first = 1 + rng.below(50)
    data.init.append(InitPiece.zeros(addend + prefix))
    for k in range(Int(count)):
        data.init.append(
            InitPiece.units([Integer.from_i128(Int128(first) + Int128(k))])
        )
        if stride > 1:
            data.init.append(InitPiece.zeros(stride - 1))
    module.items.append(Item.global_(data^))
    var link = Global(LINK, 0, 8, 8)
    link.constant = True
    link.init.append(InitPiece.addr(AddrPiece(RECORD, addend)))
    module.items.append(Item.global_(link^))

    var entry = Block("entry")
    entry.ops.append(
        Op("globaladdr", loc).attr(Attr.sym(LINK)).result("link", ptr_type(0))
    )
    entry.ops.append(load(loc, "link", "data", ptr_type(0)))
    entry.ops.append(
        Op("const", loc)
        .attr(Attr.int(Int128(index)))
        .result("index", int_type(64))
    )
    entry.ops.append(
        Op("fieldaddr", loc)
        .attr(Attr.sym(LAYOUT))
        .attr(Attr.int(1))
        .operand("data")
        .operand("index")
        .result("field", ptr_type(0))
    )
    entry.ops.append(load(loc, "field", "old", ty))
    entry.ops.append(store(loc, "new", "field"))
    entry.ops.append(
        Op("globaladdr", loc).attr(Attr.sym(RECORD)).result("base", ptr_type(0))
    )
    entry.ops.append(
        Op("const", loc)
        .attr(Attr.int(Int128(addend + prefix + index * stride)))
        .result("offset", int_type(64))
    )
    entry.ops.append(
        Op("ptradd", loc)
        .operand("base")
        .operand("offset")
        .result("check", ptr_type(0))
    )
    entry.ops.append(load(loc, "check", "stored", ty))
    entry.ops.append(Op("ret", loc).operand("old").operand("stored"))
    module.items.append(
        Item.func(
            Func(FUNCTION)
            .param("new", ty.copy())
            .result(ty.copy())
            .result(ty^)
            .block(entry^)
        )
    )

    var replacement = String(70 + rng.below(50))
    var args: List[String] = [replacement]
    var expected: List[String] = [String(first + index), replacement]
    runs.append(
        Run(
            String("@", FUNCTION),
            args^,
            SAFE_FUEL,
            Expect.values(expected^),
            False,
        )
    )
    runs.append(
        Run(String("@", FUNCTION), [String(120 + index)], SAFE_FUEL, None, True)
    )
