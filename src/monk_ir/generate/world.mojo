"""A generated module that calls the world (#47, #51's external calls,
#48's calls through a declaration's address), with the scripted world of
each run.

`@world.exchange` stores its `i8` argument in a private stack byte and passes
the byte's address and the argument to the external declaration
`@world.reply`. The world answers with a value of the declaration's result
type and writes a new byte through the escaped address. The function
returns the reply and the byte it loads after the call. The seed chooses the
reply's width, its extension marker, whether the declaration is variadic and
takes one more argument, whether it is `nocallback`, and the values.

On about half the seeds the call goes through the declaration's address
(#48, #177): `funcaddr @world.reply`, then a `call_indirect` whose
`params` and `results` are the call's types, which runs the external-call
rule as the direct call does.

`koan-ref` runs it at its script, which must fit the run, and must return
the stated values. A world's events need native code built with stubs that
replay the script, which the harness does not do yet (#46), so the module is
written apart from the seed's native program and has no run compared with
native code. Volatile accesses join it once `koan-ref` reads them (#50).
"""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.program import (
    SAFE_FUEL,
    Expect,
    Program,
    Run,
    hex_digits,
)
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Def, Op
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.location import Location, LocRef
from monk_ir.ir.module import Func, Item, Module
from monk_ir.text.chars import print_symbol

comptime FUNCTION = "world.exchange"
comptime FOREIGN = "world.reply"


def reply_widths() -> List[UInt32]:
    """The widths of the declaration's result."""
    return [8, 16, 32, 64]


def declaration(
    w: UInt32, variadic: Bool, marker: String, nocallback: Bool
) -> Extern:
    """`extern @world.reply(%p: ptr, %input: i8[, ...]) -> iW [marker]`."""
    var d = Extern(FOREIGN)
    d.params.append(Def("p", ptr_type(0)))
    d.params.append(Def("input", int_type(8)))
    d.results.append(int_type(w))
    if marker:
        d.result_attrs.append([Attr.word(marker)])
    d.variadic = variadic
    d.nocallback = nocallback
    return d^


def call_site(
    indirect: Bool, variadic: Bool, w: UInt32, loc: LocRef
) -> List[Op]:
    """The call to `@world.reply` with the escaped pointer `%p` and
    `%input`, and `%input` again when the declaration is variadic: a direct
    `call`, or a `call_indirect` through the declaration's `funcaddr`."""
    var ops = List[Op]()
    var call: Op
    if indirect:
        ops.append(
            Op("funcaddr", loc).attr(Attr.sym(FOREIGN)).result("f", ptr_type(0))
        )
        var params: List[Attr] = [
            Attr.word(ptr_type(0).name),
            Attr.word(int_type(8).name),
        ]
        if variadic:
            params.append(Attr.word(int_type(8).name))
        call = (
            Op("call_indirect", loc)
            .attr(Attr.app("params", params))
            .attr(Attr.app("results", [Attr.word(int_type(w).name)]))
            .operand("f")
        )
    else:
        call = Op("call", loc).attr(Attr.sym(FOREIGN))
    call = call^.operand("p").operand("input")
    if variadic:
        call = call^.operand("input")
    ops.append(call^.result("reply", int_type(w)))
    return ops^


def world_program(mut rng: Rng) -> Program:
    """The world module of a seed, with its runs."""
    var module = Module()
    var loc = module.locs.push(Location.unknown())
    var ws = reply_widths()
    var w = ws[Int(rng.below(UInt64(len(ws))))]
    var marker = String("")
    if w < 32 and rng.one_in(2):
        marker = "sext" if rng.one_in(2) else "zext"
    var variadic = rng.one_in(2)
    var nocallback = rng.one_in(2)
    module.items.append(
        Item.extern_(declaration(w, variadic, marker, nocallback))
    )

    var e = Block("entry")
    e.ops.append(
        Op("alloca", loc)
        .attr(Attr.word("stack"))
        .attr(Attr.word("i8"))
        .result("p", ptr_type(0))
    )
    e.ops.append(
        Op("store", loc)
        .attr(Attr.word("nonatomic"))
        .operand("input")
        .operand("p")
    )
    e.ops.extend(call_site(rng.one_in(2), variadic, w, loc))
    e.ops.append(
        Op("load", loc)
        .attr(Attr.word("nonatomic"))
        .operand("p")
        .result("changed", int_type(8))
    )
    e.ops.append(Op("ret", loc).operand("reply").operand("changed"))
    module = module^.func(
        Func(FUNCTION)
        .param("input", int_type(8))
        .result(int_type(w))
        .result(int_type(8))
        .block(e^)
    )

    var runs = List[Run]()
    var symbol = print_symbol(String(FUNCTION))
    var inputs = List[UInt64]()
    for _ in range(2):
        var input = rng.below(32)
        while input in inputs:
            input = rng.below(32)
        inputs.append(input)
        var reply = Int64(rng.below(1 << 20)) - Int64(1 << 19)
        var shift = Int64(64 - Int(w))
        reply = (reply << shift) >> shift
        var changed = 32 + rng.below(32)
        var script = String(
            "answer ",
            reply,
            "\nstore 0 0 0x",
            hex_digits(UInt32(changed), 2),
            "\n",
        )
        var expected: List[String] = [String(reply), String(changed)]
        runs.append(
            Run(
                symbol,
                [String(input)],
                SAFE_FUEL,
                Expect.values(expected^),
                False,
                None,
                script^,
            )
        )
    return Program(module^, runs^)
