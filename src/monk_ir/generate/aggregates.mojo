"""Aggregates passed by value in generated programs (#47, #53).

`@aggregates.main` fills an aggregate of the layout `@aggregates.a` in
its stack from its arguments and passes it to `@aggregates.take` as a
`byval` parameter, among zero to six `i64` constants that use up the
argument registers. One time in two it also gets an aggregate of a second
layout, `@aggregates.b`, as the `sret` result of `@aggregates.make`, or of
`@aggregates.remake`, which gets it by a `tail_call` of `@aggregates.make`,
and passes that too. It calls `@aggregates.take` directly or, one time in
three, through `call_indirect`.

`@aggregates.take` loads every field of its copies, then stores over the
first field of each, and returns what it loaded and its last constant.
`@aggregates.main` returns those results and the first field of its own
aggregate, loaded again after the call, which the callee's store must not
reach. A pointer field holds the address of an `i64` that the caller
stores, and the callee loads through it.

Each layout has one to four fields of the backend's integer widths, `f32`,
`f64` and pointers in memory 0, each once or repeated twice, at their
alignment with gaps or none. Its alignment is the largest field's, or 16
or 32, and its size may end past its last field. So the copies take each
System V class: INTEGER and SSE eightbytes in registers, MEMORY on the
stack, and an `sret` result in registers or through the hidden pointer.
A float field is stored and loaded as the integer of its width, so its
bits move through an SSE register and no NaN reaches a result.

The generator states the results of one run, which `koan-ref` must give,
and a second run, built to stay defined, is compared with native code.
"""

from monk_ir.dialects.core.types import float_type, int_type, ptr_type
from monk_ir.generate.draw import pick
from monk_ir.generate.memory import load, store
from monk_ir.generate.program import SAFE_FUEL, Expect, Run, argument
from monk_ir.generate.rng import Rng
from monk_ir.ir.aggregate import Aggregate, Field
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Item, Module
from monk_ir.text.chars import print_symbol

comptime PREFIX = "aggregates."
comptime MAIN = "aggregates.main"
comptime TAKE = "aggregates.take"
comptime MAKE = "aggregates.make"
comptime REMAKE = "aggregates.remake"
comptime STORED: Int128 = 0x5A
"""What `@aggregates.take` stores over the first field of each copy."""


@fieldwise_init
struct Slot(Copyable, Movable):
    """One value of a layout: a field, or one element of a repeated one."""

    var offset: UInt64
    """Its offset, in bytes."""
    var width: UInt32
    """The width of the integer that stores and loads it: the field's own,
    or that of its float format or its pointer."""
    var pointer: Bool
    """Whether the field is a pointer, to an `i64` that holds the value."""

    def value_type(self) -> Type:
        """The type of the value the slot gives a run: an `i64` behind a
        pointer, or the integer it is stored as."""
        return int_type(64 if self.pointer else self.width)

    def stored_type(self) -> Type:
        return ptr_type(0) if self.pointer else int_type(self.width)


@fieldwise_init
struct Shape(Copyable, Movable):
    """A layout and its slots, in field order."""

    var layout: Aggregate
    var slots: List[Slot]


def round_up(n: UInt64, a: UInt64) -> UInt64:
    """`n` rounded up to a multiple of `a`, a power of two."""
    return (n + a - 1) & ~(a - 1)


def shape(mut rng: Rng, var name: String, pointers: Bool = True) -> Shape:
    """A random layout `name` of memory 0, of one to four fields, with no
    pointer field unless `pointers`."""
    var fields = List[Field]()
    var slots = List[Slot]()
    var end: UInt64 = 0
    var align: UInt64 = 1
    for _ in range(Int(1 + rng.below(4))):
        var k = rng.below(UInt64(8) if pointers else UInt64(7))
        var widths: List[UInt32] = [8, 16, 32, 64, 128]
        var ty: Type
        var width: UInt32
        if k < 5:
            width = widths[Int(k)]
            ty = int_type(width)
        elif k == 5:
            width = 32
            ty = float_type(8, 23)
        elif k == 6:
            width = 64
            ty = float_type(11, 52)
        else:
            width = 64
            ty = ptr_type(0)
        var bytes = UInt64(width // 8)
        var offset = round_up(end, bytes)
        if rng.one_in(4):
            offset += bytes
        var count: Optional[UInt64] = None
        var n = 1
        if rng.one_in(4):
            count = UInt64(2)
            n = 2
        for j in range(n):
            slots.append(Slot(offset + UInt64(j) * bytes, width, k == 7))
        fields.append(Field(offset, ty^, count))
        end = offset + UInt64(n) * bytes
        align = max(align, bytes)
    if rng.one_in(6):
        align = max(align, UInt64(16) if rng.one_in(2) else UInt64(32))
    var size = round_up(end, align)
    if rng.one_in(5):
        size += align
    var a = Aggregate(name^, 0, size, align)
    a.fields = fields^
    return Shape(a^, slots^)


def marker(word: String, layout: String) -> List[Attr]:
    """`byval(@layout)` or `sret(@layout)`."""
    return [Attr.app(word, [Attr.sym(layout)])]


struct Builder(Movable):
    """The ops of one block, with fresh names."""

    var loc: LocRef
    var block: Block
    var next: Int

    def __init__(out self, loc: LocRef):
        self.loc = loc
        self.block = Block("entry")
        self.next = 0

    def fresh(mut self, stem: String) -> String:
        self.next += 1
        return String(stem, self.next)

    def op(mut self, var op: Op):
        self.block.ops.append(op^)

    def const(mut self, v: Int128, w: UInt32) -> String:
        var name = self.fresh("c")
        self.op(
            Op("const", self.loc).attr(Attr.int(v)).result(name, int_type(w))
        )
        return name^

    def alloca(mut self, s: Shape) -> String:
        """A stack allocation of the layout's size and alignment."""
        var name = self.fresh("m")
        var op = Op("alloca", self.loc).attr(Attr.word("stack"))
        op = op^.attr(Attr.word("i8"))
        # The text writes no count of 1.
        if s.layout.size > 1:
            op = op^.attr(Attr.int(Int128(s.layout.size)))
        op = op^.attr(Attr.app("align", [Attr.int(Int128(s.layout.align))]))
        self.op(op^.result(name, ptr_type(0)))
        return name^

    def at(mut self, base: String, offset: UInt64) -> String:
        """The address `offset` bytes past `base`."""
        if offset == 0:
            return base
        var k = self.const(Int128(offset), 64)
        var name = self.fresh("p")
        self.op(
            Op("ptradd", self.loc)
            .operand(base)
            .operand(k)
            .result(name, ptr_type(0))
        )
        return name^

    def cell(mut self, value: String) -> String:
        """A new stack `i64` that holds `value`."""
        var cell = self.fresh("cell")
        self.op(
            Op("alloca", self.loc)
            .attr(Attr.word("stack"))
            .attr(Attr.word("i64"))
            .result(cell, ptr_type(0))
        )
        self.op(store(self.loc, value, cell))
        return cell^

    def put(mut self, base: String, slot: Slot, value: String):
        """Stores `value` in `slot`: into a new `i64` behind a pointer
        field."""
        var stored = self.cell(value) if slot.pointer else value
        self.op(store(self.loc, stored, self.at(base, slot.offset)))

    def put_stored(mut self, base: String, slot: Slot, stored: String):
        """Stores `stored`, of the slot's stored type, in `slot`."""
        self.op(store(self.loc, stored, self.at(base, slot.offset)))

    def get(mut self, base: String, slot: Slot) -> String:
        """The value of `slot`: the `i64` behind a pointer field."""
        var address = self.at(base, slot.offset)
        var name = self.fresh("v")
        self.op(load(self.loc, address, name, slot.stored_type()))
        if not slot.pointer:
            return name^
        var behind = self.fresh("v")
        self.op(load(self.loc, name, behind, int_type(64)))
        return behind^


def make(s: Shape, loc: LocRef) -> Func:
    """`@aggregates.make`, which returns its arguments in an aggregate of
    the layout of `s`, its `sret` result. A pointer field's argument is
    the caller's pointer, which outlives this function's frame."""
    var b = Builder(loc)
    var f = Func(MAKE)
    var base = b.alloca(s)
    for i in range(len(s.slots)):
        var p = String("x", i)
        f = f^.param(p, s.slots[i].stored_type())
        b.put_stored(base, s.slots[i], p)
    b.op(Op("ret", loc).operand(base))
    return f^.marked_result(ptr_type(0), marker("sret", s.layout.name)).block(
        b.block.copy()
    )


def remake(s: Shape, loc: LocRef) -> Func:
    """`@aggregates.remake`, which gets its `sret` result by a `tail_call`
    of `@aggregates.make`."""
    var f = Func(REMAKE)
    var call = Op("tail_call", loc).attr(Attr.sym(MAKE))
    for i in range(len(s.slots)):
        var p = String("x", i)
        f = f^.param(p, s.slots[i].stored_type())
        call = call^.operand(p)
    return f^.marked_result(ptr_type(0), marker("sret", s.layout.name)).block(
        Block("entry").op(call^)
    )


struct Plan(Movable):
    """What `@aggregates.take` is passed, in order: for each parameter, the
    index of its aggregate in `shapes`, or -1 for a constant."""

    var shapes: List[Shape]
    var order: List[Int]
    var constants: List[Int128]

    def __init__(out self, mut rng: Rng, var shapes: List[Shape]):
        self.shapes = shapes^
        self.order = List[Int]()
        self.constants = List[Int128]()
        var left = Int(rng.below(7))
        var aggs = List[Int]()
        for i in range(len(self.shapes)):
            aggs.append(i)
        while left > 0 or len(aggs) > 0:
            if len(aggs) > 0 and (left == 0 or rng.one_in(3)):
                self.order.append(aggs.pop(0))
            else:
                self.order.append(-1)
                self.constants.append(Int128(Int64(rng.next_u64())))
                left -= 1

    def results(self) -> List[Type]:
        """The results of `@aggregates.take`: each slot of each aggregate,
        then its last constant, if any."""
        var out = List[Type]()
        for k in self.order:
            if k >= 0:
                for slot in self.shapes[k].slots:
                    out.append(slot.value_type())
        if len(self.constants) > 0:
            out.append(int_type(64))
        return out^


def take(plan: Plan, loc: LocRef) -> Func:
    """`@aggregates.take`, which loads every slot of its copies, stores
    over the first slot of each, and returns what it loaded."""
    var b = Builder(loc)
    var f = Func(TAKE)
    var got = List[String]()
    var copies = List[Int]()
    var last = String()
    for i in range(len(plan.order)):
        var k = plan.order[i]
        var p = String("a", i)
        if k < 0:
            f = f^.param(p, int_type(64))
            last = p
            continue
        ref s = plan.shapes[k]
        f = f^.marked_param(p, ptr_type(0), marker("byval", s.layout.name))
        for slot in s.slots:
            got.append(b.get(p, slot))
        copies.append(i)
    for i in copies:
        var p = String("a", i)
        ref slot = plan.shapes[plan.order[i]].slots[0]
        var v = b.const(STORED, 64 if slot.pointer else slot.width)
        # Over a pointer field, a pointer to a new `i64`: the caller's
        # `i64` behind the old one is shared, not copied.
        b.put(p, slot, v)
    if last:
        got.append(last)
    var ret = Op("ret", loc)
    for g in got:
        ret = ret^.operand(g)
    for t in plan.results():
        f = f^.result(t.copy())
    b.op(ret^)
    return f^.block(b.block.copy())


def call_take(plan: Plan, loc: LocRef, indirect: Bool) -> Op:
    """A call of `@aggregates.take`, or a `call_indirect` of `%take`, with
    no operands or results yet."""
    if not indirect:
        return Op("call", loc).attr(Attr.sym(TAKE))
    var params = List[Attr]()
    for k in plan.order:
        params.append(Attr.word("ptr" if k >= 0 else "i64"))
    var results = List[Attr]()
    for t in plan.results():
        results.append(Attr.word(t.name))
    return (
        Op("call_indirect", loc)
        .attr(Attr.app("params", params))
        .attr(Attr.app("results", results))
        .operand("take")
    )


def caller(
    plan: Plan, loc: LocRef, made: Optional[String], indirect: Bool
) -> Func:
    """`@aggregates.main`: one parameter for each slot of each aggregate.
    The first aggregate is its own; the second, if any, comes from `made`,
    `@aggregates.make` or `@aggregates.remake`."""
    var b = Builder(loc)
    var f = Func(MAIN)
    var bases = List[String]()
    for k in range(len(plan.shapes)):
        ref s = plan.shapes[k]
        var args = List[String]()
        for i in range(len(s.slots)):
            var p = String("s", k, "_", i)
            f = f^.param(p, s.slots[i].value_type())
            args.append(p)
        if k == 0 or not made:
            var base = b.alloca(s)
            for i in range(len(s.slots)):
                b.put(base, s.slots[i], args[i])
            bases.append(base)
            continue
        var r = b.fresh("made")
        var call = Op("call", loc).attr(Attr.sym(made.value()))
        for i in range(len(s.slots)):
            var a = b.cell(args[i]) if s.slots[i].pointer else args[i]
            call = call^.operand(a)
        b.op(call^.result(r, ptr_type(0)))
        bases.append(r)
    if indirect:
        b.op(
            Op("funcaddr", loc).attr(Attr.sym(TAKE)).result("take", ptr_type(0))
        )
    var call = call_take(plan, loc, indirect)
    var c = 0
    for k in plan.order:
        if k >= 0:
            call = call^.operand(bases[k])
        else:
            call = call^.operand(b.const(plan.constants[c], 64))
            c += 1
    var outs = List[String]()
    for t in plan.results():
        var r = b.fresh("r")
        call = call^.result(r, t.copy())
        outs.append(r)
    b.op(call^)
    outs.append(b.get(bases[0], plan.shapes[0].slots[0]))
    var ret = Op("ret", loc)
    for o in outs:
        ret = ret^.operand(o)
    b.op(ret^)
    for t in plan.results():
        f = f^.result(t.copy())
    f = f^.result(plan.shapes[0].slots[0].value_type())
    return f^.block(b.block.copy())


def draw_args(mut rng: Rng, plan: Plan) -> List[String]:
    """An argument for each parameter of `@aggregates.main`."""
    var out = List[String]()
    for s in plan.shapes:
        for slot in s.slots:
            out.append(argument(rng, 64 if slot.pointer else slot.width))
    return out^


def expected(plan: Plan, args: List[String]) -> List[String]:
    """The results of `@aggregates.main` on `args`: the slots in the order
    that `@aggregates.take` takes them, its last constant, and the first
    slot of the first aggregate."""
    var starts = List[Int]()
    var n = 0
    for s in plan.shapes:
        starts.append(n)
        n += len(s.slots)
    var out = List[String]()
    for k in plan.order:
        if k >= 0:
            for i in range(len(plan.shapes[k].slots)):
                out.append(args[starts[k] + i])
    if len(plan.constants) > 0:
        out.append(String(plan.constants[len(plan.constants) - 1]))
    out.append(args[0])
    return out^


def add(mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef):
    """Add the layouts, `@aggregates.main` and the functions it calls, and
    its two runs."""
    var shapes = List[Shape]()
    shapes.append(shape(rng, String(PREFIX, "a")))
    var made: Optional[String] = None
    if rng.one_in(2):
        shapes.append(shape(rng, String(PREFIX, "b")))
        made = String(REMAKE) if rng.one_in(2) else String(MAKE)
    var indirect = rng.one_in(3)
    var plan = Plan(rng, shapes^)
    for s in plan.shapes:
        module.items.append(Item.aggregate(s.layout.copy()))
    if made:
        module = module^.func(make(plan.shapes[1], loc))
        if made.value() == REMAKE:
            module = module^.func(remake(plan.shapes[1], loc))
    module = module^.func(take(plan, loc))
    module = module^.func(caller(plan, loc, made, indirect))
    var symbol = print_symbol(String(MAIN))
    var stated = draw_args(rng, plan)
    var values = expected(plan, stated)
    var other = draw_args(rng, plan)
    # No run is made twice.
    while other == stated:
        other = draw_args(rng, plan)
    runs.append(Run(symbol, stated^, SAFE_FUEL, Expect.values(values^), False))
    runs.append(Run(symbol^, other^, SAFE_FUEL, None, True))
