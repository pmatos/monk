"""Function addresses and calls through them in generated programs (#47,
#48).

`@functions.table` stores the addresses of two functions, taken with
`funcaddr`, into a stack table in an order that the seed chooses. It loads
the entry at its argument's low bit, then the other entry, and calls each
with `call_indirect`. It returns both pointers and both results. Each target
returns its own index, so the results tell the targets apart. Its two runs,
one for each low bit, are built to stay defined. The harness relates each
native pointer to the start of a function of the module, one to one, so a
native `funcaddr` that gives both functions one address, or an address that
starts no function, fails. `koan-ref` does not name the function that a
pointer points to (#160), so only the results of the calls catch a native
`funcaddr` that swaps the two targets.
"""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.memory import load, store
from monk_ir.generate.program import SAFE_FUEL, Run
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol

comptime FUNCTION = "functions.table"


def targets() -> List[String]:
    """The functions whose addresses the table holds."""
    return ["functions.first", "functions.second"]


def call_through(loc: LocRef, p: String, r: String) -> Op:
    """`%r: i8 = call_indirect params() results(i8) %p`."""
    return (
        Op("call_indirect", loc)
        .attr(Attr.app("params", List[Attr]()))
        .attr(Attr.app("results", [Attr.word("i8")]))
        .operand(p)
        .result(r, int_type(8))
    )


def add(mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef):
    """Add `@functions.table`, the two functions whose addresses it holds,
    and its runs."""
    var names = targets()
    for i in range(2):
        module = module^.func(
            Func(names[i])
            .result(int_type(8))
            .block(
                Block("entry")
                .op(
                    Op("const", loc)
                    .attr(Attr.int(Int128(i)))
                    .result("v", int_type(8))
                )
                .op(Op("ret", loc).operand("v"))
            )
        )
        runs.append(Run(print_symbol(names[i]), [], SAFE_FUEL, None, True))

    var e = Block("entry")
    e.ops.append(
        Op("alloca", loc)
        .attr(Attr.word("stack"))
        .attr(Attr.word(ptr_type(0).name))
        .attr(Attr.int(2))
        .result("table", ptr_type(0))
    )
    e.ops.append(
        Op("const", loc)
        .attr(Attr.int(Int128(MemLayout.default().pointer_units())))
        .result("stride", int_type(64))
    )
    e.ops.append(
        Op("ptradd", loc)
        .operand("table")
        .operand("stride")
        .result("second", ptr_type(0))
    )
    var swapped = rng.one_in(2)
    for i in range(2):
        var name = String("f", i)
        e.ops.append(
            Op("funcaddr", loc)
            .attr(Attr.sym(names[1 - i if swapped else i]))
            .result(name, ptr_type(0))
        )
        e.ops.append(store(loc, name, "table" if i == 0 else "second"))
    e.ops.append(Op("const", loc).attr(Attr.int(1)).result("one", int_type(64)))
    e.ops.append(
        Op("and", loc).operand("i").operand("one").result("bit", int_type(64))
    )
    e.ops.append(
        Op("mul", loc)
        .operand("bit")
        .operand("stride")
        .result("offset", int_type(64))
    )
    e.ops.append(
        Op("ptradd", loc)
        .operand("table")
        .operand("offset")
        .result("entry", ptr_type(0))
    )
    e.ops.append(load(loc, "entry", "p", ptr_type(0)))
    e.ops.append(
        Op("sub", loc)
        .operand("stride")
        .operand("offset")
        .result("rest", int_type(64))
    )
    e.ops.append(
        Op("ptradd", loc)
        .operand("table")
        .operand("rest")
        .result("other", ptr_type(0))
    )
    e.ops.append(load(loc, "other", "q", ptr_type(0)))
    e.ops.append(call_through(loc, "p", "a"))
    e.ops.append(call_through(loc, "q", "b"))
    e.ops.append(
        Op("ret", loc).operand("p").operand("q").operand("a").operand("b")
    )
    module = module^.func(
        Func(FUNCTION)
        .param("i", int_type(64))
        .result(ptr_type(0))
        .result(ptr_type(0))
        .result(int_type(8))
        .result(int_type(8))
        .block(e^)
    )
    var even = Int128(Int64(rng.next_u64())) & ~Int128(1)
    var symbol = print_symbol(String(FUNCTION))
    runs.append(Run(symbol, [String(even)], SAFE_FUEL, None, True))
    runs.append(Run(symbol^, [String(even + 1)], SAFE_FUEL, None, True))
