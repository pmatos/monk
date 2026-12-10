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

The backend does not lower `asm`, so every run states its end and runs on
`koan-ref` alone. `koan-ref` runs inline assembly beside callbacks and
volatile accesses (#197), but no generated program combines them yet (#47),
so these blocks have a module of their own.
"""

from monk_ir.dialects.core.types import int_type
from monk_ir.generate.program import SAFE_FUEL, Expect, Program, Run
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import Location, LocRef
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol, quote

comptime ENTRY = "asm.entry"
comptime TARGET = "host"
comptime FAULT = "target exception"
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


def key_row(template: String, w: UInt32, x: Int, value: Int64) -> String:
    """The keyed row that gives `value` to the pure block on `x`."""
    return String(
        "key asm(",
        quote(String(TARGET)),
        ", ",
        quote(template),
        ', "=r,r", clobbers(), effects()) results(',
        int_type(w).name,
        ") args(val(i8, ",
        x,
        ")) reads() returned(values(",
        value,
        "), actions())\n",
    )


def wrapped(v: Int64, w: UInt32) -> Int64:
    """`v` wrapped to `w` bits and read as signed."""
    var shift = Int64(64 - Int(w))
    return (v << shift) >> shift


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
    e.ops.append(ret^)
    module = module^.func(f^.block(e^))

    # Drawn after the module, so that a seed's module is the one it had
    # before the run values could vary.
    var runs = List[Run]()
    var symbol = print_symbol(String(ENTRY))
    var inputs = List[Int]()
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
        var expect: Expect
        if faults and (i == 0 or rng.one_in(2)):
            script = String('ub "', FAULT, '"\n')
            expect = Expect.ub()
        else:
            if faults:
                script += "answer\n"
            script += key_row(pure, w, x, k)
            script += String("answer ", o, "\n")
            var values: List[String] = [String(k), String(o)]
            if twice:
                values.append(String(k))
            expect = Expect.values(values^)
        runs.append(
            Run(symbol, [String(x)], SAFE_FUEL, expect^, False, None, script^)
        )
    return Program(module^, runs^)
