"""A generated module of inline assembly blocks that the world answers
(#47, #52's `asm`), with the scripted world of each run.

`@asm.entry` takes an `i8` and runs host blocks on it. A pure block, with
`effects()`, is answered by a keyed row of its run's script, which gives its
value for that argument and adds nothing to the trace. On about half the
seeds the pure block runs twice, and the one row answers both. An observable
block takes the next ordered `answer` of the script. The function returns the
pure block's value, the observable block's, and the pure block's again when
it runs twice. On about half the seeds a block that declares `may_ub` and
`observable` runs first. The first run's script answers it with a target
exception, and that run ends in UB; the second run's does so on about half of
those seeds, and otherwise answers it empty. The seed chooses the templates,
the result width, the repeat, the faulting block, which runs fault and the
values.

On about half the seeds, drawn after every other draw, `@asm.entry` then
stores its argument in two stack bytes and passes their address to the
external declaration `@asm.ask`, and the world calls back the exported
`@asm.back` on that address before it answers (#197). The callback reads
the first byte, with a volatile load on about half of those seeds, runs an
effects-free block and an observable block on it, stores the observable
block's value in the first byte with a volatile store and the effects-free
block's in the second, and returns the byte it read, which the world
discards. Inside the callback, the observable block and the volatile
accesses take their answers from the run's one ordered cursor, and the
effects-free block its keyed row from the run's one table. `@asm.entry`
then also returns the reply and both bytes. A run that faults at its
first block reaches no call.

The backend does not lower `asm`, so every run states its end and runs on
`koan-ref` alone, and the harness never builds this module.
"""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.program import SAFE_FUEL, Expect, Program, Run
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Def, Op
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.globals import EXPORTED
from monk_ir.ir.location import Location, LocRef
from monk_ir.ir.module import Func, Item, Module
from monk_ir.text.chars import print_symbol, quote

comptime ENTRY = "asm.entry"
comptime TARGET = "host"
comptime FAULT = "target exception"
comptime FOREIGN = "asm.ask"
comptime CALLBACK = "asm.back"
comptime ASM_STREAM: UInt64 = 0xD1B54A32D192ED03
"""Mixed into a seed for the module of inline assembly blocks, so that its
draws do not repeat those of the seed's program, world module or text."""


def block(
    template: String,
    constraints: String,
    var effects: List[Attr],
    loc: LocRef,
) -> Op:
    """`asm "host" template constraints clobbers() effects(...)`."""
    return (
        Op("asm", loc)
        .attr(Attr.string(TARGET))
        .attr(Attr.string(template))
        .attr(Attr.string(constraints))
        .attr(Attr.app("clobbers", List[Attr]()))
        .attr(Attr.app("effects", effects))
    )


def key_row_of(
    template: String, result: String, x: Int, value: Int64
) -> String:
    """The keyed row that gives `value` to the effects-free block
    `template`, of result type `result`, on the byte `x`."""
    return String(
        "key asm(",
        quote(String(TARGET)),
        ", ",
        quote(template),
        ', "=r,r", clobbers(), effects()) results(',
        result,
        ") args(val(i8, ",
        x,
        ")) reads() returned(values(",
        value,
        "), actions())\n",
    )


def key_row(template: String, w: UInt32, x: Int, value: Int64) -> String:
    """The keyed row that gives `value` to the pure block on `x`."""
    return key_row_of(template, int_type(w).name, x, value)


def wrapped(v: Int64, w: UInt32) -> Int64:
    """`v` wrapped to `w` bits and read as signed."""
    var shift = Int64(64 - Int(w))
    return (v << shift) >> shift


def byte_value(mut rng: Rng) -> Int64:
    """A byte, read as signed."""
    return Int64(rng.below(256)) - 128


def ask() -> Extern:
    """`extern @asm.ask(%p: ptr) -> i8`, which may call back."""
    var d = Extern(FOREIGN)
    d.params.append(Def("p", ptr_type(0)))
    d.results.append(int_type(8))
    return d^


def back(pure: String, seen: String, volatile_load: Bool, loc: LocRef) -> Func:
    """`@asm.back(%q: ptr) -> i8`, exported: reads the byte at `%q`, with a
    volatile load when `volatile_load`, runs the effects-free block `pure`
    and the observable block `seen` on it, stores the observable block's
    value at `%q` with a volatile store and the pure block's one byte past,
    and returns the byte it read."""
    var load = Op("load", loc).attr(Attr.word("nonatomic"))
    if volatile_load:
        load = load^.attr(Attr.word("volatile"))
    var f = (
        Func(CALLBACK)
        .param("q", ptr_type(0))
        .result(int_type(8))
        .block(
            Block("entry")
            .op(load^.operand("q").result("v", int_type(8)))
            .op(
                block(pure, "=r,r", List[Attr](), loc)
                .operand("v")
                .result("kb", int_type(8))
            )
            .op(
                block(seen, "=r,r", [Attr.word("observable")], loc)
                .operand("v")
                .result("c", int_type(8))
            )
            .op(
                Op("store", loc)
                .attr(Attr.word("nonatomic"))
                .attr(Attr.word("volatile"))
                .operand("c")
                .operand("q")
            )
            .op(Op("const", loc).attr(Attr.int(1)).result("one", int_type(64)))
            .op(
                Op("ptradd", loc)
                .operand("q")
                .operand("one")
                .result("q1", ptr_type(0))
            )
            .op(
                Op("store", loc)
                .attr(Attr.word("nonatomic"))
                .operand("kb")
                .operand("q1")
            )
            .op(Op("ret", loc).operand("v"))
        )
    )
    f.linkage = EXPORTED
    return f^


def calls_out(loc: LocRef) -> List[Op]:
    """`@asm.entry`'s call of `@asm.ask` on two stack bytes that hold `%x`
    first, and its loads of both bytes after the call."""
    var ops = List[Op]()
    ops.append(
        Op("alloca", loc)
        .attr(Attr.word("stack"))
        .attr(Attr.word("i16"))
        .result("p", ptr_type(0))
    )
    ops.append(
        Op("store", loc).attr(Attr.word("nonatomic")).operand("x").operand("p")
    )
    ops.append(
        Op("call", loc)
        .attr(Attr.sym(FOREIGN))
        .operand("p")
        .result("r", int_type(8))
    )
    ops.append(
        Op("load", loc)
        .attr(Attr.word("nonatomic"))
        .operand("p")
        .result("b", int_type(8))
    )
    ops.append(Op("const", loc).attr(Attr.int(1)).result("one", int_type(64)))
    ops.append(
        Op("ptradd", loc).operand("p").operand("one").result("p1", ptr_type(0))
    )
    ops.append(
        Op("load", loc)
        .attr(Attr.word("nonatomic"))
        .operand("p1")
        .result("b1", int_type(8))
    )
    return ops^


def assembly_program(mut rng: Rng) -> Program:
    """The inline assembly module of a seed, with its runs."""
    var module = Module()
    module.target = String(TARGET)
    var loc = module.locs.push(Location.unknown())
    var widths: List[UInt32] = [8, 16, 32, 64]
    var w = widths[Int(rng.below(UInt64(len(widths))))]
    var pure = String("pure.", rng.below(1000))
    var seen = String("io.", rng.below(1000))
    var twice = rng.one_in(2)
    var faults = rng.one_in(2)

    # Drawn after the templates and before any other draw, as they were
    # when the module was built first; the module takes no draw.
    var inputs = List[Int]()
    var scripts = List[String]()
    var returns = List[Bool]()
    var expected = List[List[String]]()
    for i in range(2):
        var x = Int(rng.below(64)) - 32
        while x in inputs:
            x = Int(rng.below(64)) - 32
        inputs.append(x)
        var k = wrapped(Int64(rng.below(1 << 20)) - Int64(1 << 19), w)
        var o = wrapped(Int64(rng.below(1 << 20)) - Int64(1 << 19), w)
        while o == k:
            o = wrapped(Int64(rng.below(1 << 20)) - Int64(1 << 19), w)
        var script = String("")
        var values = List[String]()
        var returned = True
        if faults and (i == 0 or rng.one_in(2)):
            script = String('ub "', FAULT, '"\n')
            returned = False
        else:
            if faults:
                script += "answer\n"
            script += key_row(pure, w, x, k)
            script += String("answer ", o, "\n")
            values = [String(k), String(o)]
            if twice:
                values.append(String(k))
        scripts.append(script^)
        returns.append(returned)
        expected.append(values^)

    # Drawn after every other draw, so a seed without the call writes the
    # module and runs it had before.
    var calls = rng.one_in(2)
    var volatile_load = False
    var back_pure = String("")
    var back_seen = String("")
    if calls:
        volatile_load = rng.one_in(2)
        back_pure = String("back.", rng.below(1000))
        back_seen = String("turn.", rng.below(1000))
        for i in range(2):
            var v = Int64(inputs[i])
            # The script names the stack bytes by their escape handle, 0:
            # they are the first and only allocation the call lets escape.
            var script = String("callback ", print_symbol(String(CALLBACK)))
            script += " ptr(0, 0)\n"
            if volatile_load:
                v = byte_value(rng)
                while v == Int64(inputs[i]):
                    v = byte_value(rng)
                script += String("answer ", v, "\n")
            var kb = byte_value(rng)
            # Neither byte the first one holds before the store, so a lost
            # store shows.
            var c = byte_value(rng)
            while c == v or c == Int64(inputs[i]):
                c = byte_value(rng)
            var r = byte_value(rng)
            script += key_row_of(back_pure, int_type(8).name, Int(v), kb)
            script += String("answer ", c, "\nanswer\nanswer ", r, "\n")
            if returns[i]:
                scripts[i] += script
                expected[i].append(String(r))
                expected[i].append(String(c))
                expected[i].append(String(kb))

    if calls:
        module.items.append(Item.extern_(ask()))
        module = module^.func(back(back_pure, back_seen, volatile_load, loc))
    var e = Block("entry")
    if faults:
        e.ops.append(
            block(
                "ud2", "", [Attr.word("may_ub"), Attr.word("observable")], loc
            )
        )
    e.ops.append(
        block(pure, "=r,r", List[Attr](), loc)
        .operand("x")
        .result("k", int_type(w))
    )
    if twice:
        e.ops.append(
            block(pure, "=r,r", List[Attr](), loc)
            .operand("x")
            .result("k2", int_type(w))
        )
    e.ops.append(
        block(seen, "=r,r", [Attr.word("observable")], loc)
        .operand("x")
        .result("o", int_type(w))
    )
    var ret = Op("ret", loc).operand("k").operand("o")
    var f = (
        Func(ENTRY)
        .param("x", int_type(8))
        .result(int_type(w))
        .result(int_type(w))
    )
    if twice:
        ret = ret^.operand("k2")
        f = f^.result(int_type(w))
    if calls:
        e.ops.extend(calls_out(loc))
        ret = ret^.operand("r").operand("b").operand("b1")
        f = f^.result(int_type(8)).result(int_type(8)).result(int_type(8))
    e.ops.append(ret^)
    module = module^.func(f^.block(e^))

    var runs = List[Run]()
    var symbol = print_symbol(String(ENTRY))
    for i in range(2):
        var expect = Expect.ub()
        if returns[i]:
            expect = Expect.values(expected[i].copy())
        runs.append(
            Run(
                symbol,
                [String(inputs[i])],
                SAFE_FUEL,
                expect^,
                False,
                None,
                scripts[i].copy(),
            )
        )
    return Program(module^, runs^)
