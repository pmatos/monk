"""A generated module that passes aggregates by value to and from the world
(#47, #53's stage 8), with the scripted world of each run.

`@byvalue.main` fills an aggregate of the layout `@byvalue.a` in its
stack from its arguments and passes it to the external declaration
`@byvalue.send` as a `byval` parameter, among zero to six `i64` constants
that use up the argument registers. The world sees a fresh copy, the
escaped allocation of handle 0. Then `@byvalue.main` gets an aggregate of
the layout `@byvalue.b` as the `sret` result of `@byvalue.fill`, whose
slot the world gets first and fills by its stores. It returns `send`'s
answer, the first field of its own aggregate, loaded again after the
call, and every field of the filled one.

On about half the seeds the module exports `@byvalue.peek`, which takes
an aggregate of `@byvalue.a` as a `byval` parameter, loads every field,
stores over the first and returns what it loaded. The world calls it back
on its copy before it answers `send`, and on about half of the runs it
stores over the copy's first field first. On about half the seeds the
module exports `@byvalue.build`, which returns its arguments in an
aggregate of `@byvalue.b`, its `sret` result, and the world calls it back
too. Its slot is a stack object of the frame that the world answers in,
and it escapes, so `fill`'s slot is then the escaped allocation of handle
2. On about half of the runs the world's answer to `send` stores over the
first field of its copy, which the caller's aggregate must not see.

The layouts are drawn as `aggregates.shape` draws them, without pointer
fields, so each takes a System V class, and the world writes each field's
bytes, little-endian. A callback's results go to the world, which
discards them, so only the run's trace shows them.

`koan-ref` runs it at its script, which must fit the run, and must return
the stated values. The harness also judges the module's scripted native
build at each run's script against `koan-ref` (#199). On about half the
seeds `@byvalue.main` calls `send` through `funcaddr` and `call_indirect`,
and on about half `fill`, which copies and fills as the declaration's
markers say, as a direct call does. The seed draws these last, so its runs
are those of the module with direct calls.
"""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.aggregates import (
    STORED,
    Builder,
    Plan,
    Shape,
    Slot,
    marker,
    shape,
)
from monk_ir.generate.program import (
    SAFE_FUEL,
    Expect,
    Program,
    Run,
    boundary_value,
    hex_digits,
)
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Def, Op
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.globals import EXPORTED
from monk_ir.ir.location import Location, LocRef
from monk_ir.ir.module import Func, Item, Module
from monk_ir.ir.signature import push_attrs
from monk_ir.text.chars import print_symbol

comptime MAIN = "byvalue.main"
comptime SEND = "byvalue.send"
comptime FILL = "byvalue.fill"
comptime PEEK = "byvalue.peek"
comptime BUILD = "byvalue.build"
comptime SENT = "byvalue.a"
"""The layout of the aggregate that `@byvalue.send` takes."""
comptime FILLED = "byvalue.b"
"""The layout of the aggregate that `@byvalue.fill` gives."""


def send_declaration(plan: Plan) -> Extern:
    """`extern @byvalue.send(...) -> i64`, with a `byval` parameter for the
    aggregate and an `i64` for each constant, in the plan's order."""
    var d = Extern(SEND)
    for i in range(len(plan.order)):
        var p = String("a", i)
        if plan.order[i] < 0:
            d.params.append(Def(p, int_type(64)))
            continue
        d.params.append(Def(p, ptr_type(0)))
        push_attrs(d.param_attrs, i, marker("byval", SENT))
    d.results.append(int_type(64))
    return d^


def fill_declaration() -> Extern:
    """`extern @byvalue.fill(%x: i64) -> ptr sret(@byvalue.b)`."""
    var d = Extern(FILL)
    d.params.append(Def("x", int_type(64)))
    d.results.append(ptr_type(0))
    push_attrs(d.result_attrs, 0, marker("sret", FILLED))
    return d^


def peek(s: Shape, loc: LocRef) -> Func:
    """`@byvalue.peek`, exported: loads every field of its copy, stores over
    the first, and returns what it loaded."""
    var b = Builder(loc)
    var got = List[String]()
    for slot in s.slots:
        got.append(b.get("p", slot))
    b.put("p", s.slots[0], b.const(STORED, s.slots[0].width))
    var ret = Op("ret", loc)
    for g in got:
        ret = ret^.operand(g)
    b.op(ret^)
    var f = Func(PEEK).marked_param("p", ptr_type(0), marker("byval", SENT))
    for slot in s.slots:
        f = f^.result(slot.value_type())
    f.linkage = EXPORTED
    return f^.block(b.block.copy())


def build(s: Shape, loc: LocRef) -> Func:
    """`@byvalue.build`, exported: returns its arguments in an aggregate of
    the layout of `s`, its `sret` result."""
    var b = Builder(loc)
    var f = Func(BUILD)
    var base = b.alloca(s)
    for i in range(len(s.slots)):
        var p = String("x", i)
        f = f^.param(p, s.slots[i].stored_type())
        b.put_stored(base, s.slots[i], p)
    b.op(Op("ret", loc).operand(base))
    f = f^.marked_result(ptr_type(0), marker("sret", FILLED))
    f.linkage = EXPORTED
    return f^.block(b.block.copy())


def callee(
    mut b: Builder,
    symbol: String,
    indirect: Bool,
    params: List[String],
    result: String,
    loc: LocRef,
) -> Op:
    """A `call` of the declaration `symbol`, or, when `indirect`, a
    `call_indirect` of its `funcaddr`, with no operands but the callee's
    address and no results yet."""
    if not indirect:
        return Op("call", loc).attr(Attr.sym(symbol))
    var name = String("to_", symbol[byte=8:])
    b.op(Op("funcaddr", loc).attr(Attr.sym(symbol)).result(name, ptr_type(0)))
    var words = List[Attr]()
    for t in params:
        words.append(Attr.word(t))
    return (
        Op("call_indirect", loc)
        .attr(Attr.app("params", words))
        .attr(Attr.app("results", [Attr.word(result)]))
        .operand(name)
    )


def caller(
    plan: Plan, filled: Shape, sends: Bool, fills: Bool, loc: LocRef
) -> Func:
    """`@byvalue.main`: a parameter for each field of its aggregate, then
    `%x`, which it passes to `@byvalue.fill`. It calls `send` through its
    `funcaddr` when `sends`, and `fill` when `fills`."""
    ref sent = plan.shapes[0]
    var b = Builder(loc)
    var f = Func(MAIN)
    var base = b.alloca(sent)
    for i in range(len(sent.slots)):
        var p = String("s", i)
        f = f^.param(p, sent.slots[i].value_type())
        b.put(base, sent.slots[i], p)
    f = f^.param("x", int_type(64))
    var params = List[String]()
    for k in plan.order:
        params.append("ptr" if k >= 0 else "i64")
    var call = callee(b, SEND, sends, params, "i64", loc)
    var c = 0
    for k in plan.order:
        if k >= 0:
            call = call^.operand(base)
        else:
            call = call^.operand(b.const(plan.constants[c], 64))
            c += 1
    b.op(call^.result("reply", int_type(64)))
    var outs: List[String] = ["reply", b.get(base, sent.slots[0])]
    var fill = callee(b, FILL, fills, ["i64"], "ptr", loc)
    b.op(fill^.operand("x").result("filled", ptr_type(0)))
    for slot in filled.slots:
        outs.append(b.get("filled", slot))
    var ret = Op("ret", loc)
    for o in outs:
        ret = ret^.operand(o)
    b.op(ret^)
    f = f^.result(int_type(64)).result(sent.slots[0].value_type())
    for slot in filled.slots:
        f = f^.result(slot.value_type())
    return f^.block(b.block.copy())


def units(v: Int128, width: UInt32) -> String:
    """The bytes of `v` at `width` bits, little-endian, as a `store` action
    spells them."""
    var out = String()
    for j in range(Int(width // 8)):
        var byte = UInt32(Int((v >> Int128(8 * j)) & 0xFF))
        out += String(" 0x", hex_digits(byte, 2))
    return out^


def put(handle: Int, slot: Slot, v: Int128) -> String:
    """The action that stores `v` over `slot` of the escaped allocation of
    `handle`."""
    return String(
        "store ", handle, " ", slot.offset, units(v, slot.width), "\n"
    )


def values(mut rng: Rng, s: Shape) -> List[Int128]:
    """A value for each field of `s`."""
    var out = List[Int128]()
    for slot in s.slots:
        out.append(boundary_value(rng, slot.width))
    return out^


def spelled(vs: List[Int128]) -> List[String]:
    var out = List[String]()
    for v in vs:
        out.append(String(v))
    return out^


def world_byvalue_program(mut rng: Rng) -> Program:
    """The module of a seed that passes aggregates to and from the world,
    with its runs."""
    var module = Module()
    var loc = module.locs.push(Location.unknown())
    var shapes = List[Shape]()
    shapes.append(shape(rng, String(SENT), False))
    var filled = shape(rng, String(FILLED), False)
    var plan = Plan(rng, shapes^)
    var peeks = rng.one_in(2)
    var builds = rng.one_in(2)
    module.items.append(Item.aggregate(plan.shapes[0].layout.copy()))
    module.items.append(Item.aggregate(filled.layout.copy()))
    module.items.append(Item.extern_(send_declaration(plan)))
    module.items.append(Item.extern_(fill_declaration()))
    if peeks:
        module = module^.func(peek(plan.shapes[0], loc))
    if builds:
        module = module^.func(build(filled, loc))

    ref sent = plan.shapes[0]
    var slot = 2 if builds else 1
    var runs = List[Run]()
    var drawn = List[List[Int128]]()
    var symbol = print_symbol(String(MAIN))
    for _ in range(2):
        var args = values(rng, sent)
        # No run is made twice.
        while len(drawn) > 0 and args == drawn[0]:
            args = values(rng, sent)
        drawn.append(args.copy())
        var x = boundary_value(rng, 64)
        var script = String()
        if peeks:
            script += String(
                "callback ", print_symbol(String(PEEK)), " ptr(0, 0)\n"
            )
            if rng.one_in(2):
                script += put(
                    0, sent.slots[0], boundary_value(rng, sent.slots[0].width)
                )
        if builds:
            script += String("callback ", print_symbol(String(BUILD)))
            for v in spelled(values(rng, filled)):
                script += String(" ", v)
            script += "\n"
        var reply = boundary_value(rng, 64)
        script += String("answer ", reply, "\n")
        if rng.one_in(2):
            script += put(
                0, sent.slots[0], boundary_value(rng, sent.slots[0].width)
            )
        script += "answer\n"
        var made = values(rng, filled)
        for i in range(len(filled.slots)):
            script += put(slot, filled.slots[i], made[i])
        var expected: List[String] = [String(reply), String(args[0])]
        expected.extend(spelled(made))
        var spelled_args = spelled(args)
        spelled_args.append(String(x))
        runs.append(
            Run(
                symbol,
                spelled_args^,
                SAFE_FUEL,
                Expect.values(expected^),
                False,
                None,
                script^,
            )
        )
    # Drawn after every other draw, so the runs are those of the module
    # with direct calls.
    var sends = rng.one_in(2)
    var fills = rng.one_in(2)
    module = module^.func(caller(plan, filled, sends, fills, loc))
    return Program(module^, runs^)
