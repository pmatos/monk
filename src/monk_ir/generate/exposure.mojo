"""Pointers as integers in generated programs (#47, pmatos/funk#232).

`@memory.exposed` exposes a stack array's address with `ptr_expose`, adds
an element's offset to the integer and turns it back into a pointer with
`ptr_from_int`. It stores its argument through that pointer and reads it
back through `ptradd`. It then stores the argument with its low bit
flipped through the array's own pointer and reads it back through a pointer
rebuilt from the exposed address. Half the seeds pass that address through
a stack slot first. The results never depend on which address the spec
gives the array, so a run stays defined and makes no choice.
"""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.memory import load, store
from monk_ir.generate.program import (
    SAFE_FUEL,
    Expect,
    Run,
    argument,
    boundary_value,
)
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol

comptime FUNCTION = "memory.exposed"


def widths() -> List[UInt32]:
    """The element widths: those of the backend whose arguments the
    generator spells as signed decimals."""
    return [8, 16, 32, 64]


def add(mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef):
    """Add `@memory.exposed` to `module`, with a run whose results the
    generator states and one built to stay defined."""
    var ws = widths()
    var w = ws[Int(rng.below(UInt64(len(ws))))]
    var ty = int_type(w)
    var index = 1 + rng.below(4)
    var offset = Int128(index) * Int128(MemLayout.default().bits_units(w))
    var e = Block("entry")
    e.ops.append(
        Op("alloca", loc)
        .attr(Attr.word("stack"))
        .attr(Attr.word(ty.name))
        .attr(Attr.int(Int128(index + 1)))
        .result("p", ptr_type(0))
    )
    e.ops.append(Op("ptr_expose", loc).operand("p").result("a", int_type(64)))
    e.ops.append(
        Op("const", loc).attr(Attr.int(offset)).result("k", int_type(64))
    )
    e.ops.append(
        Op("add", loc).operand("a").operand("k").result("b", int_type(64))
    )
    e.ops.append(Op("ptr_from_int", loc).operand("b").result("q", ptr_type(0)))
    e.ops.append(store(loc, "x", "q"))
    e.ops.append(
        Op("ptradd", loc).operand("p").operand("k").result("r", ptr_type(0))
    )
    e.ops.append(load(loc, "r", "v", ty))
    e.ops.append(Op("const", loc).attr(Attr.int(1)).result("one", ty.copy()))
    e.ops.append(
        Op("xor", loc).operand("x").operand("one").result("y", ty.copy())
    )
    e.ops.append(store(loc, "y", "p"))
    var address = String("a")
    if rng.one_in(2):
        e.ops.append(
            Op("alloca", loc)
            .attr(Attr.word("stack"))
            .attr(Attr.word("i64"))
            .result("s", ptr_type(0))
        )
        e.ops.append(store(loc, "a", "s"))
        e.ops.append(load(loc, "s", "c", int_type(64)))
        address = "c"
    e.ops.append(
        Op("ptr_from_int", loc).operand(address).result("t", ptr_type(0))
    )
    e.ops.append(load(loc, "t", "u", ty))
    e.ops.append(Op("ret", loc).operand("v").operand("u"))
    module = module^.func(
        Func(FUNCTION)
        .param("x", ty.copy())
        .result(ty.copy())
        .result(ty.copy())
        .block(e^)
    )

    var value = boundary_value(rng, w)
    var x = String(value)
    var flipped = String(value ^ 1)
    var symbol = print_symbol(String(FUNCTION))
    var expected: List[String] = [x, flipped^]
    runs.append(Run(symbol, [x], SAFE_FUEL, Expect.values(expected^), False))
    var other = argument(rng, w)
    while other == x:
        other = argument(rng, w)
    runs.append(Run(symbol^, [other^], SAFE_FUEL, None, True))
