"""The body of a generated function as it is built: the values in scope at
the end of a block so far, the ops of the block that define them, and every
value name the function has taken, with the functions of the module that a
call may name. funk's generator `Body`, of `generate.rs`, with the methods
that `bounded.rs` adds to it that make no op of their own.
"""

from monk_ir.dialects.core.types import int_width
from monk_ir.generate.draw import Widths, name, pick
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Type
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.body import Block, Def, Op
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import FuncType


@fieldwise_init
struct Callee(Copyable, Movable):
    """A function of the module: its symbol and its type."""

    var name: String
    """The function's symbol."""
    var ty: FuncType
    """The function's type."""


struct Body(Copyable, Movable):
    """The values in scope at the end of a block so far, the ops of the
    block that define them, and every value name the function has taken,
    with the functions of the module that a call may name."""

    var widths: Widths
    """The widths that the function's types take."""
    var safe: Bool
    """Every value it makes must stay defined."""
    var calls_left: UInt32
    """How many more calls `bounded.mojo` may add on this path."""
    var keys: List[LocRef]
    """The references of the module's location table."""
    var funcs: List[Callee]
    """The functions that a call may name."""
    var values: List[Def]
    """The integer values in scope, with their types."""
    var memory_ops: Bool
    """Whether the body may hold the ops of `pointers.mojo`."""
    var layout: List[MemLayout]
    """The module's data layout, which declares the memories that its
    pointers may name besides memory 0."""
    var aggregates: List[Aggregate]
    """The module's aggregates' layouts, which `fieldaddr` may name."""
    var pointers: List[Def]
    """The pointers in scope, with their types."""
    var ops: List[Op]
    """The ops of the block so far."""
    var taken: List[String]
    """Every value name that the function has taken."""

    def __init__(
        out self,
        widths: Widths,
        safe: Bool,
        var keys: List[LocRef],
        var funcs: List[Callee],
    ):
        """A body with no values, ops or names yet."""
        self.widths = widths
        self.safe = safe
        self.calls_left = 0
        self.keys = keys^
        self.funcs = funcs^
        self.values = List[Def]()
        self.memory_ops = False
        self.layout = List[MemLayout]()
        self.aggregates = List[Aggregate]()
        self.pointers = List[Def]()
        self.ops = List[Op]()
        self.taken = List[String]()

    def with_memories(
        mut self, layout: List[MemLayout], aggregates: List[Aggregate]
    ):
        """Lets the body hold the ops of `pointers.mojo`, on the memories
        that `layout` declares and with the aggregates' layouts
        `aggregates`."""
        self.memory_ops = True
        self.layout = layout.copy()
        self.aggregates = aggregates.copy()

    def of_type(self, t: Type) -> List[String]:
        """The names of the values of type `t`."""
        var out = List[String]()
        for v in self.values:
            if v.ty == t:
                out.append(v.name)
        return out^

    def casts_to(self, t: Type) -> List[Tuple[String, String]]:
        """The width changes to type `t` of the values so far, each as the
        op's name and its operand: `zext` and `sext` of a narrower integer,
        and `trunc` of a wider one."""
        var n = int_width(t).value()
        var out = List[Tuple[String, String]]()
        for v in self.values:
            var m = int_width(v.ty).value()
            if m < n:
                out.append((String("zext"), v.name))
                out.append((String("sext"), v.name))
            elif m > n:
                out.append((String("trunc"), v.name))
        return out^

    def fresh_name(mut self, mut rng: Rng) -> String:
        """A value name that the function does not define yet, which it now
        takes."""
        var n = name(rng, False)
        while n in self.taken:
            n = name(rng, False)
        self.taken.append(n)
        return n^

    def loc(self, mut rng: Rng) -> LocRef:
        """A reference of the module's location table."""
        return self.keys[pick(rng, len(self.keys))]

    def result_of(mut self, mut rng: Rng, var op: Op, t: Type) -> String:
        """Adds `op`, with one new result of type `t`, and returns the
        result."""
        var n = self.fresh_name(rng)
        self.ops.append(op^.result(n, t.copy()))
        self.values.append(Def(n, t.copy()))
        return n^

    def pointer_of(mut self, mut rng: Rng, var op: Op, t: Type) -> String:
        """Adds `op`, with one new pointer result of type `t`, and returns
        the result."""
        var n = self.fresh_name(rng)
        self.ops.append(op^.result(n, t.copy()))
        self.pointers.append(Def(n, t.copy()))
        return n^

    def allow_calls(mut self):
        """Allows the calls of one path through an iteration."""
        self.calls_left = 1 if self.safe else 6

    def take_block(
        mut self, label: String, params: List[Def], var term: Op
    ) -> Block:
        """The block `label` with `params`, the ops so far, which it takes,
        and `term` at the end."""
        var b = Block(label)
        b.params = params.copy()
        b.ops = self.ops^
        self.ops = List[Op]()
        return b^.op(term^)
