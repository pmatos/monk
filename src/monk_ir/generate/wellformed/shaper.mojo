"""What a function defines, and what the new ops of a well-formed module may
name: funk's `Shaper` of `generate/wellformed.rs`, with the ops it makes.

Each new op still decodes: its operands are values the function defines,
somewhere, of the types its name and attributes need, and its results have
new names. The parser finds an operand's type wherever its definition
stands, at any depth (`Func.typeOf`), so an op may use a value defined
later, in another block or in a region. A region an op owns is kept in the
`inner` of the body the op goes in, so the ops that make regions take that
body.
"""

from monk_ir.dialects.core.types import (
    core_type,
    int_type,
    memory,
    ptr_type,
)
from monk_ir.generate.draw import Widths, constant, name, pick, symbol, width
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.attr import attr
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Body, Def, Op, Region, Succ
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func

comptime WELL_FORMED_MODULES: UInt64 = 600
"""How many modules, from seed 0, the round trips over well-formed modules
generate, of each kind of `Dialects`."""

comptime TOY_OP = "toy.any"
"""The toy op: any attributes, operands, results and regions decode."""

comptime TOY_TYPE = "toy.flag"
"""The toy dialect's one type, which an external declaration may take
(#106)."""


def region_kinds() -> List[String]:
    """The kinds that generated regions name: words of a dialect, which the
    text writes after a region's `{`, whatever dialects the reader holds
    (funk's `REGION_KINDS`)."""
    return ["toy.graph", "gpu.warp", "toy.a.b"]


def item_kinds() -> List[String]:
    """The kinds of the generated items of a dialect's kind (funk's
    `ITEM_KINDS`)."""
    return ["toy.cell", "gpu.kernel", "toy.a.b"]


@fieldwise_init
struct PointerDef(Copyable, Movable):
    """A pointer that `field_addr`, `global_addr` or `func_addr` defines,
    with its memory."""

    var name: String
    """The pointer's name."""
    var memory: UInt32
    """The pointer's memory."""


def fresh(mut rng: Rng, mut taken: List[String]) -> String:
    """A name that `taken` does not hold yet, which it now does."""
    var n = name(rng, False)
    while n in taken:
        n = String(n, ".", len(taken))
    taken.append(n)
    return n^


def insert(mut rng: Rng, mut ops: List[Op], var op: Op):
    """Inserts `op` anywhere in `ops`: before, among or after the
    others."""
    var at = Int(rng.below(UInt64(len(ops) + 1)))
    ops.insert(at, op^)


struct Shaper(Movable):
    """What a function defines, and what its new ops may name."""

    var symbols: List[String]
    """The symbols of the module's functions."""
    var keys: List[LocRef]
    """The references of the module's location table."""
    var toy: Bool
    """Whether `TOY_OP` may be used."""
    var values: List[Def]
    """Every value the function defines, at any depth, with its type, but
    its pointers and the values of other dialects' types."""
    var pointers: List[PointerDef]
    """The pointers that the function defines, with their memories: those
    of the valid module it starts from (`pointers.mojo`) and those that
    `field_addr`, `global_addr` and `func_addr` define."""
    var taken: List[String]
    """Every value name taken: defined, or named as undefined."""
    var labels: List[String]
    """Every label taken: of a block at any depth, or named as
    undefined."""

    def __init__(
        out self,
        f: Func,
        symbols: List[String],
        keys: List[LocRef],
        toy: Bool,
    ):
        """The shaper of `f`, whose module's functions are `symbols` and
        whose table's references are `keys`."""
        self.symbols = symbols.copy()
        self.keys = keys.copy()
        self.toy = toy
        var defs = f.params.copy()
        for b in f.body.blocks:
            defs.extend(b.params.copy())
            for op in b.ops:
                defs.extend(op.results.copy())
        self.values = List[Def]()
        self.pointers = List[PointerDef]()
        self.taken = List[String]()
        self.labels = List[String]()
        for b in f.body.blocks:
            self.labels.append(b.label)
        for d in defs:
            self.taken.append(d.name)
            self.keep(d)

    def loc(self, mut rng: Rng) -> LocRef:
        """A reference for an op: one of the table's, or now and then one
        that is in no entry."""
        if len(self.keys) == 0 or rng.one_in(10):
            return LocRef(UInt32(rng.next_u64()))
        return self.keys[pick(rng, len(self.keys))]

    def keep(mut self, d: Def):
        """Keeps the value `d` that the function defines among the
        pointers when it is one, among the values when it is of another core
        type, and nowhere when its type is another dialect's, which no op
        of the shaper takes."""
        var n = memory(d.ty)
        if n:
            self.pointers.append(PointerDef(d.name, n.value()))
        elif core_type(d.ty):
            self.values.append(d.copy())

    def define(mut self, mut rng: Rng, var t: Type) -> Def:
        """A new value of type `t`, which the caller defines."""
        var n = fresh(rng, self.taken)
        var d = Def(n^, t^)
        self.keep(d)
        return d^

    def define_pointer(mut self, mut rng: Rng, n: UInt32) -> Def:
        """A new pointer of memory `n`, which the caller defines."""
        var v = fresh(rng, self.taken)
        self.pointers.append(PointerDef(v, n))
        return Def(v^, ptr_type(n))

    def undefined_value(mut self, mut rng: Rng) -> String:
        """A value name that the function does not define."""
        return fresh(rng, self.taken)

    def undefined_label(mut self, mut rng: Rng) -> String:
        """A label that the function does not define."""
        return fresh(rng, self.labels)

    def ty(self, mut rng: Rng) -> Type:
        """A type: often one that a value of the function has."""
        if len(self.values) > 0 and rng.one_in(2):
            return self.values[pick(rng, len(self.values))].ty.copy()
        return int_type(width(rng, Widths.ANY))

    def block(mut self, mut rng: Rng, depth: UInt32, mut body: Body) -> Block:
        """A block of up to two arguments and up to three ops, with a new
        label."""
        var b = Block(fresh(rng, self.labels))
        for _ in range(Int(rng.below(3))):
            var t = self.ty(rng)
            b.params.append(self.define(rng, t^))
        for _ in range(Int(rng.below(4))):
            b.ops.append(self.op(rng, depth, body))
        return b^

    def add_regions(
        mut self, mut rng: Rng, depth: UInt32, mut body: Body
    ) -> List[Int]:
        """One or two regions of up to three blocks each, a third of them of
        a kind from `region_kinds`, kept in `body`: the indices to give an
        op."""
        var out = List[Int]()
        for _ in range(Int(1 + rng.below(2))):
            var blocks = List[Block]()
            for _ in range(Int(rng.below(4))):
                blocks.append(self.block(rng, depth, body))
            var region = Region(blocks^)
            if rng.one_in(3):
                var kinds = region_kinds()
                region = region^.with_kind(kinds[pick(rng, len(kinds))])
            out.append(body.add_region(region^))
        return out^

    def op(mut self, mut rng: Rng, depth: UInt32, mut body: Body) -> Op:
        """A random op of the function: a constant, an op on values it
        defines, a call, a branch, a return or a toy op; below depth three,
        it may own regions."""
        var k = rng.below(7)
        var op: Op
        if k == 0:
            var undefined = rng.one_in(2)
            op = self.call(rng, undefined)
        elif k == 1:
            op = Op("ret", self.loc(rng))
            op.operands = self.uses(rng)
        elif k == 2:
            op = self.branch(rng)
        elif k == 3 and self.toy:
            op = self.toy_op(rng)
        elif (k == 4 or k == 5) and len(self.values) > 0:
            var v = self.values[pick(rng, len(self.values))].copy()
            var y = self.use_of(rng, v.ty)
            var other = y.value() if y else v.name
            var c = rng.below(3)
            var head: String
            var operands: List[String]
            if c == 0:
                head = "freeze"
                operands = [v.name]
            elif c == 1:
                head = "add"
                operands = [v.name, other]
            else:
                head = "xor"
                operands = [other, v.name]
            op = Op(head, self.loc(rng))
            op.operands = operands^
            op.results.append(self.define(rng, v.ty.copy()))
        else:
            var w = width(rng, Widths.ANY)
            op = self.constant_op(rng, w)
        if depth < 3 and rng.one_in(4):
            op.regions.extend(self.add_regions(rng, depth + 1, body))
        return op^

    def constant_op(mut self, mut rng: Rng, w: UInt32) -> Op:
        """A `const` of a new value of `iW`."""
        var loc = self.loc(rng)
        var op = Op("const", loc).attr(constant(rng, w))
        op.results.append(self.define(rng, int_type(w)))
        return op^

    def uses(self, mut rng: Rng) -> List[String]:
        """Up to two values the function defines, of any types."""
        var out = List[String]()
        if len(self.values) == 0:
            return out^
        for _ in range(Int(rng.below(3))):
            out.append(self.values[pick(rng, len(self.values))].name)
        return out^

    def use_of(self, mut rng: Rng, t: Type) -> Optional[String]:
        """A value of type `t` that the function defines, if there is
        one."""
        var same = List[String]()
        for v in self.values:
            if v.ty == t:
                same.append(v.name)
        if len(same) == 0:
            return None
        return same[pick(rng, len(same))]

    def branch(mut self, mut rng: Rng) -> Op:
        """A `br` to one block, or a `cond_br` on an `i1` to two: blocks of
        the function or not, passing values it defines or not."""
        var op = Op("br", self.loc(rng))
        var c = self.use_of(rng, int_type(1))
        if c and rng.one_in(2):
            op = Op("cond_br", op.loc).operand(c.value())
        var count = 1 if op.name == "br" else 2
        for _ in range(count):
            var label: String
            if rng.one_in(3):
                label = self.undefined_label(rng)
            else:
                label = self.labels[pick(rng, len(self.labels))]
            var args = List[String]()
            for _ in range(Int(rng.below(3))):
                if len(self.values) == 0 or rng.one_in(4):
                    args.append(self.undefined_value(rng))
                else:
                    args.append(self.values[pick(rng, len(self.values))].name)
            op.succs.append(Succ(label^, args^))
        return op^

    def call(mut self, mut rng: Rng, undefined: Bool) -> Op:
        """A `call`, of a symbol that names no function of the module when
        `undefined` is set or the module has none, with values the function
        defines and results of any types."""
        var callee: String
        if undefined or len(self.symbols) == 0:
            callee = symbol(rng)
            while callee in self.symbols:
                callee = symbol(rng)
        else:
            callee = self.symbols[pick(rng, len(self.symbols))]
        var op = Op("call", self.loc(rng)).attr(Attr.sym(callee^))
        op.operands = self.uses(rng)
        for _ in range(Int(rng.below(3))):
            var t = self.ty(rng)
            op.results.append(self.define(rng, t^))
        return op^

    def toy_op(mut self, mut rng: Rng) -> Op:
        """`TOY_OP` with up to three attributes, and up to two operands and
        results; the core op `const` when the toy op may not be used."""
        if not self.toy:
            var op = Op("const", self.loc(rng)).attr(Attr.word("true"))
            op.results.append(self.define(rng, int_type(1)))
            return op^
        var op = Op(TOY_OP, self.loc(rng))
        for _ in range(Int(rng.below(4))):
            op.attrs.append(attr(rng, 0))
        op.operands = self.uses(rng)
        for _ in range(Int(rng.below(3))):
            var t = self.ty(rng)
            op.results.append(self.define(rng, t^))
        return op^
