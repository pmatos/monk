"""Ops, blocks, regions and a function's body (`lean/Koan/Syntax/Module.lean`):
the port of the ops, blocks and regions of funk's `ir/module.rs`, and of
`ir/region.rs`.

Every op has the same shape, whatever its dialect (G0): results, a name,
attributes, operands, successors, regions and a location reference. Ops are
data checked through the op registry, not a closed type
(ADR-2026-10-30-1146). Values, labels and symbols are referred to by name,
stored without their sigils, exactly as the producer wrote them.

Regions nest to any depth: an op owns regions, which hold blocks of ops,
which own regions in turn. A Mojo type cannot hold itself, so a function's
`Body` keeps its own blocks, and every region nested at any depth under them
in one list, `inner`; an op's `regions` are indices into the `inner` of the
body that holds it. A walk over a body, `parts`, keeps its path on the heap,
so nothing takes stack per level of nesting.
"""

from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.location import LocRef

comptime ROOT = -1
"""The region of a `Part` that is the body's own."""

comptime REGION = 0
"""A part that is a region."""
comptime BLOCK = 1
"""A part that is a block."""
comptime OP = 2
"""A part that is an op."""


@fieldwise_init
struct Def(Copyable, Equatable, Movable, Writable):
    """A definition of a value: its name, without `%`, and its type."""

    var name: String
    """The value's name."""
    var ty: Type
    """The value's type."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes `%name: ty`."""
        writer.write("%", self.name, ": ", self.ty)


@fieldwise_init
struct Succ(Copyable, Equatable, Movable, Writable):
    """A successor of a terminator: the label of the block control may go
    to, and the values passed to that block's arguments (H1)."""

    var label: String
    """The target block's label, without `^`."""
    var args: List[String]
    """One value for each argument of the target block."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes `^label(%a, %b)`, with no parentheses for no arguments."""
        writer.write("^", self.label)
        for i in range(len(self.args)):
            writer.write("(" if i == 0 else ", ", "%", self.args[i])
        if len(self.args) > 0:
            writer.write(")")


@fieldwise_init
struct Op(Copyable, Equatable, Movable):
    """An op in place, in a block, in the spec's order of parts. `loc` is a
    plain field: no op exists without a location (H8)."""

    var results: List[Def]
    """The values the op defines, with their types."""
    var name: String
    """The op's name, such as `add` or `toy.mix`."""
    var attrs: List[Attr]
    """The op's attributes, such as the value of a `const`."""
    var operands: List[String]
    """The values the op uses, by name."""
    var succs: List[Succ]
    """The blocks a terminator may go to. Only terminators have them."""
    var regions: List[Int]
    """The regions the op owns, as indices into its body's `inner`. No
    core op has one."""
    var loc: LocRef
    """The op's location reference into the module's location table."""

    def __init__(out self, var name: String, loc: LocRef):
        """An op named `name` at location `loc`, with no parts yet. The
        builder checks nothing else: the verifier does."""
        self.results = List[Def]()
        self.name = name^
        self.attrs = List[Attr]()
        self.operands = List[String]()
        self.succs = List[Succ]()
        self.regions = List[Int]()
        self.loc = loc

    def result(var self, var name: String, var ty: Type) -> Op:
        """Adds the result `%name: ty`."""
        self.results.append(Def(name^, ty^))
        return self^

    def attr(var self, var a: Attr) -> Op:
        """Adds an attribute."""
        self.attrs.append(a^)
        return self^

    def operand(var self, var name: String) -> Op:
        """Adds the operand `%name`."""
        self.operands.append(name^)
        return self^

    def succ(var self, var label: String, var args: List[String]) -> Op:
        """Adds the successor `^label(args)`."""
        self.succs.append(Succ(label^, args^))
        return self^

    def region(var self, index: Int) -> Op:
        """Adds the region at `index` of its body's `inner`."""
        self.regions.append(index)
        return self^

    def same_head(self, other: Op) -> Bool:
        """Whether the two ops are equal but for their regions."""
        return (
            self.results == other.results
            and self.name == other.name
            and self.attrs == other.attrs
            and self.operands == other.operands
            and self.succs == other.succs
            and self.loc == other.loc
            and len(self.regions) == len(other.regions)
        )


@fieldwise_init
struct Block(Copyable, Equatable, Movable):
    """A block: a label, typed arguments, and ops whose last op is the
    block's terminator."""

    var label: String
    """The block's label, without `^`."""
    var params: List[Def]
    """The block's arguments."""
    var ops: List[Op]
    """The block's ops."""

    def __init__(out self, var label: String):
        """A block labelled `label`, with no arguments and no ops yet."""
        self.label = label^
        self.params = List[Def]()
        self.ops = List[Op]()

    def param(var self, var name: String, var ty: Type) -> Block:
        """Adds the argument `%name: ty`."""
        self.params.append(Def(name^, ty^))
        return self^

    def op(var self, var op: Op) -> Block:
        """Adds an op at the end."""
        self.ops.append(op^)
        return self^


@fieldwise_init
struct Region(Copyable, Equatable, Movable):
    """A region nested in a body: its kind and its blocks, the first of
    which is its entry. `None` is the core's kind, a control-flow graph
    whose ops run in order (ADR-2026-10-29-2005); a dialect's kind is a word
    of that dialect, such as `toy.graph` (ADR-2026-11-09-1543)."""

    var kind: Optional[String]
    """The region's kind, or `None` for the core's kind."""
    var blocks: List[Block]
    """The region's blocks."""

    def __init__(out self, var blocks: List[Block]):
        """A region of the core's kind with these blocks."""
        self.kind = None
        self.blocks = blocks^

    def with_kind(var self, var kind: String) -> Region:
        """The region with the kind `kind`, a word of a dialect."""
        self.kind = kind^
        return self^


@fieldwise_init
struct Part(Copyable, Equatable, ImplicitlyCopyable, Movable):
    """A region, a block or an op of a body, by where it is."""

    var kind: Int
    """REGION, BLOCK or OP."""
    var region: Int
    """The region: ROOT for the body's own, or an index into `inner`."""
    var block: Int
    """The block's index in the region, for a block or an op."""
    var op: Int
    """The op's index in the block, for an op."""


struct Body(Copyable, Equatable, Movable):
    """A function's body: its own region's kind and blocks, and every region
    nested under them, at any depth."""

    var kind: Optional[String]
    """The kind of the body's own region, `None` for the core's."""
    var blocks: List[Block]
    """The body's own blocks."""
    var inner: List[Region]
    """Every region nested in the body, which ops name by index."""

    def __init__(out self):
        """An empty body of the core's kind."""
        self.kind = None
        self.blocks = List[Block]()
        self.inner = List[Region]()

    def __init__(out self, var blocks: List[Block]):
        """A body of the core's kind with these blocks."""
        self.kind = None
        self.blocks = blocks^
        self.inner = List[Region]()

    def add_region(mut self, var r: Region) -> Int:
        """Adds a nested region and returns its index, for an op's
        `regions`."""
        self.inner.append(r^)
        return len(self.inner) - 1

    def region_kind(self, region: Int) -> Optional[String]:
        """The kind of the region `region`: ROOT, or an index into
        `inner`."""
        if region == ROOT:
            return self.kind
        return self.inner[region].kind

    def region_len(self, region: Int) -> Int:
        """The number of blocks of the region `region`."""
        if region == ROOT:
            return len(self.blocks)
        return len(self.inner[region].blocks)

    def block_at(self, region: Int, b: Int) -> Block:
        """A copy of the block at `b` of the region `region`."""
        if region == ROOT:
            return self.blocks[b].copy()
        return self.inner[region].blocks[b].copy()

    def op_at(self, p: Part) -> Op:
        """A copy of the op at `p`."""
        if p.region == ROOT:
            return self.blocks[p.block].ops[p.op].copy()
        return self.inner[p.region].blocks[p.block].ops[p.op].copy()

    def parts(self) -> List[Part]:
        """The blocks and ops under the body, at any depth, in depth-first
        order: each block, then each of its ops followed by the parts of the
        op's regions, each region before its blocks. The path is kept on
        the heap."""
        var out = List[Part]()
        # The regions still to walk, last first, and where each one is.
        var todo = List[Part]()
        todo.append(Part(REGION, ROOT, 0, 0))
        while len(todo) > 0:
            var p = todo.pop()
            if p.kind == REGION:
                if p.region != ROOT:
                    out.append(p)
                # Its blocks and their ops, in order, reach the output before
                # anything after them: push them last first.
                var stack = List[Part]()
                for b in range(self.region_len(p.region)):
                    stack.append(Part(BLOCK, p.region, b, 0))
                for i in range(len(stack) - 1, -1, -1):
                    todo.append(stack[i])
            elif p.kind == BLOCK:
                out.append(p)
                var n = self.ops_len(p.region, p.block)
                for o in range(n - 1, -1, -1):
                    todo.append(Part(OP, p.region, p.block, o))
            else:
                out.append(p)
                var regions = self.op_regions(p)
                for i in range(len(regions) - 1, -1, -1):
                    todo.append(Part(REGION, regions[i], 0, 0))
        return out^

    def ops_len(self, region: Int, b: Int) -> Int:
        """The number of ops of the block at `b` of `region`."""
        if region == ROOT:
            return len(self.blocks[b].ops)
        return len(self.inner[region].blocks[b].ops)

    def op_regions(self, p: Part) -> List[Int]:
        """The regions of the op at `p`."""
        if p.region == ROOT:
            return self.blocks[p.block].ops[p.op].regions.copy()
        return self.inner[p.region].blocks[p.block].ops[p.op].regions.copy()

    def __eq__(self, other: Body) -> Bool:
        """Whether the two bodies are the same tree: the same kinds, blocks
        and ops at the same places, wherever their nested regions are kept
        in `inner`."""
        if self.kind != other.kind or len(self.blocks) != len(other.blocks):
            return False
        var a = self.parts()
        var b = other.parts()
        if len(a) != len(b):
            return False
        for i in range(len(a)):
            var x = a[i]
            var y = b[i]
            if x.kind != y.kind:
                return False
            if x.kind == REGION:
                if self.region_kind(x.region) != other.region_kind(y.region):
                    return False
                if self.region_len(x.region) != other.region_len(y.region):
                    return False
            elif x.kind == BLOCK:
                var bx = self.block_at(x.region, x.block)
                var by = other.block_at(y.region, y.block)
                if bx.label != by.label or bx.params != by.params:
                    return False
                if len(bx.ops) != len(by.ops):
                    return False
            elif not self.op_at(x).same_head(other.op_at(y)):
                return False
        return True
