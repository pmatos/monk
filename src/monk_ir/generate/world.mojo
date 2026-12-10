"""A generated module that calls the world (#47, #51's external calls and
callbacks, #48's calls through a declaration's address), with the scripted
world of each run.

`@world.exchange` stores its `i8` argument in a private stack byte and passes
the byte's address and the argument to the external declaration
`@world.reply`. The world answers with a value of the declaration's result
type and writes a new byte through the escaped address. On about half the
seeds whose declaration is not `nocallback`, the module also exports
`@world.bump`, and the world instead calls it back on that address before
it answers, on about half of the runs with a `store` action on the request
that writes the byte first. The callback adds the seed's constant to the
byte and returns the byte it read, which the world discards. The function
returns the reply and the byte it loads after the call, and the value of
its volatile load when it has one. The seed chooses the reply's width, its
extension marker, whether the declaration is variadic and takes one more
argument, whether it is `nocallback`, whether the module exports
`@world.bump` and its constant, whether the call goes through the
declaration's address and where it takes it, which accesses are volatile,
and the values.

On about half the seeds the call goes through the declaration's address
(#48, #177): `funcaddr @world.reply`, then a `call_indirect` whose
`params` and `results` are the call's types, which runs the external-call
rule as the direct call does. On about half of those, the address comes
from the global `@world.table` instead (#182, #217): two 8-byte slots,
`const` or not, whose initializer holds `addr(@world.reply)` and
`addr(@world.reply, K)`, K from 1 to 64, in an order the seed chooses. The
function loads the first through `globaladdr` and `ptradd` and calls it,
then loads the second and returns it last, so each run also states the
pointer K units past the declaration's start.

Volatile accesses (#50, #168) are events that the world answers at the
script's cursor. On about half the seeds the store of the argument is
volatile, and the script opens with its empty `answer`. On about half,
a volatile load of the byte comes before the plain one. Its `answer V`
ends the script, V differs from the byte the plain load then finds, and
the function returns V as its third result. On about half the seeds that
export `@world.bump`, the callback's store is volatile, and its empty
`answer` comes after the request's actions, before the reply.

`koan-ref` runs it at its script, which must fit the run, and must return
the stated values. The harness also judges the module's scripted native
build at each run's script against `koan-ref` (#199). The module is
written apart from the seed's program because each of its runs needs a
build for its own script, while `monk build` builds the seed's program
once for all its runs.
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
from monk_ir.ir.globals import EXPORTED, AddrPiece, Global, InitPiece
from monk_ir.ir.location import Location, LocRef
from monk_ir.ir.module import Func, Item, Module
from monk_ir.text.chars import print_symbol

comptime FUNCTION = "world.exchange"
comptime FOREIGN = "world.reply"
comptime CALLBACK = "world.bump"
comptime TABLE = "world.table"


def access(var name: String, volatile: Bool, loc: LocRef) -> Op:
    """A `load` or `store` named `name`: `nonatomic`, and `volatile` when
    `volatile`."""
    var op = Op(name^, loc).attr(Attr.word("nonatomic"))
    if volatile:
        op = op^.attr(Attr.word("volatile"))
    return op^


def callback(k: Int128, volatile: Bool, loc: LocRef) -> Func:
    """`@world.bump(%p: ptr) -> i8`, exported: adds `k` to the byte at `%p`
    and returns the byte it read. Its store is volatile when `volatile`."""
    var f = (
        Func(CALLBACK)
        .param("p", ptr_type(0))
        .result(int_type(8))
        .block(
            Block("entry")
            .op(
                access("load", False, loc).operand("p").result("v", int_type(8))
            )
            .op(Op("const", loc).attr(Attr.int(k)).result("k", int_type(8)))
            .op(
                Op("add", loc)
                .operand("v")
                .operand("k")
                .result("s", int_type(8))
            )
            .op(access("store", volatile, loc).operand("s").operand("p"))
            .op(Op("ret", loc).operand("v"))
        )
    )
    f.linkage = EXPORTED
    return f^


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


@fieldwise_init
struct Table(Copyable, Movable):
    """`@world.table`: whether it is `const`, whether the moved address
    comes first, and how many units past `@world.reply`'s start it
    points."""

    var constant: Bool
    var swapped: Bool
    var moved: UInt64

    def global_(self) -> Global:
        """The global, with its two addresses in the table's order."""
        var g = Global(TABLE, 0, 16, 8)
        g.constant = self.constant
        var plain = InitPiece.addr(AddrPiece(FOREIGN, 0))
        var moved = InitPiece.addr(AddrPiece(FOREIGN, self.moved))
        if self.swapped:
            g.init.append(moved^)
            g.init.append(plain^)
        else:
            g.init.append(plain^)
            g.init.append(moved^)
        return g^

    def slot(self, plain: Bool, var name: String, loc: LocRef) -> List[Op]:
        """Load the plain or the moved address from its slot into `%name`."""
        var at = Int128(8) if plain == self.swapped else Int128(0)
        var offset = String(name, ".at")
        var slot = String(name, ".slot")
        var ops = List[Op]()
        ops.append(
            Op("globaladdr", loc)
            .attr(Attr.sym(TABLE))
            .result(String(name, ".table"), ptr_type(0))
        )
        ops.append(
            Op("const", loc).attr(Attr.int(at)).result(offset, int_type(64))
        )
        ops.append(
            Op("ptradd", loc)
            .operand(String(name, ".table"))
            .operand(offset)
            .result(slot, ptr_type(0))
        )
        ops.append(
            access("load", False, loc).operand(slot).result(name^, ptr_type(0))
        )
        return ops^


def call_site(
    indirect: Bool,
    table: Optional[Table],
    variadic: Bool,
    w: UInt32,
    loc: LocRef,
) -> List[Op]:
    """The call to `@world.reply` with the escaped pointer `%p` and
    `%input`, and `%input` again when the declaration is variadic: a direct
    `call`, or a `call_indirect` through the declaration's `funcaddr` or
    through the address in `table`."""
    var ops = List[Op]()
    var call: Op
    if indirect:
        if table:
            ops.extend(table.value().slot(True, "f", loc))
        else:
            ops.append(
                Op("funcaddr", loc)
                .attr(Attr.sym(FOREIGN))
                .result("f", ptr_type(0))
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


def wrapped_i8(v: Int128) -> Int128:
    """`v` wrapped to `i8` and read as signed."""
    return (v << 120) >> 120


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

    var bump = Int128(0)
    if not nocallback and rng.one_in(2):
        bump = Int128(1 + rng.below(100))
    var inputs = List[UInt64]()
    var requests = List[String]()
    var replies = List[String]()
    var answers = List[String]()
    var changes = List[Int128]()
    for _ in range(2):
        var input = rng.below(32)
        while input in inputs:
            input = rng.below(32)
        inputs.append(input)
        var reply = Int64(rng.below(1 << 20)) - Int64(1 << 19)
        var shift = Int64(64 - Int(w))
        reply = (reply << shift) >> shift
        replies.append(String(reply))
        if bump != 0:
            var request = String(
                "callback ", print_symbol(String(CALLBACK)), " ptr(0, 0)\n"
            )
            var before = Int128(input)
            if rng.one_in(2):
                var byte = 32 + rng.below(96)
                before = Int128(byte)
                request += String(
                    "store 0 0 0x", hex_digits(UInt32(byte), 2), "\n"
                )
            changes.append(wrapped_i8(before + bump))
            requests.append(request^)
            answers.append(String("answer ", reply, "\n"))
        else:
            var byte = 32 + rng.below(32)
            changes.append(Int128(byte))
            requests.append(String(""))
            answers.append(
                String(
                    "answer ",
                    reply,
                    "\nstore 0 0 0x",
                    hex_digits(UInt32(byte), 2),
                    "\n",
                )
            )
    # Drawn after the runs' values, so the seed's other draws are those it
    # had before the call could go through the declaration's address, and
    # before the accesses could be volatile. The volatile load's answers
    # are drawn last, as the runs are built.
    var indirect = rng.one_in(2)
    var volatile_store = rng.one_in(2)
    var volatile_load = rng.one_in(2)
    var volatile_bump = bump != 0 and rng.one_in(2)

    var scripts = List[String]()
    var expected = List[List[String]]()
    for i in range(2):
        var script = String("answer\n") if volatile_store else String("")
        script += requests[i]
        if volatile_bump:
            script += "answer\n"
        script += answers[i]
        var values: List[String] = [replies[i], String(changes[i])]
        if volatile_load:
            var seen = Int128(rng.below(256)) - 128
            while seen == changes[i]:
                seen = Int128(rng.below(256)) - 128
            script += String("answer ", seen, "\n")
            values.append(String(seen))
        scripts.append(script^)
        expected.append(values^)
    # Drawn after every other draw, so a seed without the table writes the
    # module and runs it had before.
    var table = Optional[Table](None)
    if indirect and rng.one_in(2):
        var constant = rng.one_in(2)
        var swapped = rng.one_in(2)
        table = Table(constant, swapped, 1 + rng.below(64))
        module.items.append(Item.global_(table.value().global_()))
        # The table is global 0 of memory 0, and the declaration's id comes
        # after it and the definitions, `@world.bump` when it is exported and
        # `@world.exchange`.
        var id = 3 if bump != 0 else 2
        for i in range(2):
            expected[i].append(
                String("ptr(", id, ", ", table.value().moved, ")")
            )

    var runs = List[Run]()
    var symbol = print_symbol(String(FUNCTION))
    for i in range(2):
        runs.append(
            Run(
                symbol,
                [String(inputs[i])],
                SAFE_FUEL,
                Expect.values(expected[i].copy()),
                False,
                None,
                scripts[i].copy(),
            )
        )

    if bump != 0:
        module = module^.func(callback(bump, volatile_bump, loc))
    var e = Block("entry")
    e.ops.append(
        Op("alloca", loc)
        .attr(Attr.word("stack"))
        .attr(Attr.word("i8"))
        .result("p", ptr_type(0))
    )
    e.ops.append(
        access("store", volatile_store, loc).operand("input").operand("p")
    )
    e.ops.extend(call_site(indirect, table, variadic, w, loc))
    if volatile_load:
        e.ops.append(
            access("load", True, loc).operand("p").result("seen", int_type(8))
        )
    e.ops.append(
        access("load", False, loc).operand("p").result("changed", int_type(8))
    )
    var ret = Op("ret", loc).operand("reply").operand("changed")
    var f = (
        Func(FUNCTION)
        .param("input", int_type(8))
        .result(int_type(w))
        .result(int_type(8))
    )
    if volatile_load:
        ret = ret^.operand("seen")
        f = f^.result(int_type(8))
    if table:
        e.ops.extend(table.value().slot(False, "moved", loc))
        ret = ret^.operand("moved")
        f = f^.result(ptr_type(0))
    e.ops.append(ret^)
    module = module^.func(f^.block(e^))
    return Program(module^, runs^)
