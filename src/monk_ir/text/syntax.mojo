"""A text read by the grammar of `lean/Koan/Text/Grammar.lean`, before
anything is decoded: the port of funk's `text/syntax.rs`.

Items keep the generic shape of the grammar, with no node for any kind of
item. A body of blocks is read straight into the IR's `Body`, which is
generic already, and the position of each part that decoding can reject is
kept beside it: a kind, an attribute, a type, a definition, an op's name and
each operand. Bodies of items nest to any depth, so an item that holds items
names their list in `SModule.bodies`.
"""

from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Body, Def
from monk_ir.ir.location import LocTable
from monk_ir.text.errors import TextPos


@fieldwise_init
struct DefPos(Copyable, ImplicitlyCopyable, Movable):
    """Where a definition `%x: T` stands: its name and its type."""

    var name: TextPos
    var ty: TextPos


@fieldwise_init
struct PosAttr(Copyable, Movable):
    """An attribute and where it stands."""

    var attr: Attr
    var pos: TextPos


@fieldwise_init
struct PosType(Copyable, Movable):
    """A type and where it stands."""

    var ty: Type
    var pos: TextPos


@fieldwise_init
struct PosDef(Copyable, Movable):
    """A definition and where its parts stand."""

    var def_: Def
    var pos: DefPos


struct BodyPos(Copyable, Movable):
    """Where the parts of a body of blocks stand, each list in the order of
    the text, which is the order of a depth-first walk of the blocks."""

    var defs: List[DefPos]
    """Each argument of a block and each result of an op."""
    var ops: List[TextPos]
    """The name of each op."""
    var operands: List[TextPos]
    """Each operand of each op."""

    def __init__(out self):
        """No positions."""
        self.defs = List[DefPos]()
        self.ops = List[TextPos]()
        self.operands = List[TextPos]()


comptime NO_BODY = -1
"""The `items` of an item whose body is blocks."""


struct SItem(Copyable, Movable):
    """An item starts with its kind word or `func export`, then its symbol,
    parameters, results, attributes and body. Each parameter and result
    carries the attributes after its type. Parameters may end in `...`."""

    var kind: String
    var kind_pos: TextPos
    var nocallback: Bool
    """Whether an external declaration promises to make no callbacks."""
    var exported: Bool
    """Whether a function bears the export marker before its symbol."""
    var name: String
    var params: List[PosDef]
    var param_attrs: List[List[PosAttr]]
    """The attributes of each parameter."""
    var variadic: Optional[TextPos]
    """Where the `...` that ends the parameters stands, if they end in it."""
    var results: List[PosType]
    var result_attrs: List[List[PosAttr]]
    """The attributes of each result but the last, whose attributes start
    `attrs`."""
    var attrs: List[PosAttr]
    var blocks: Body
    """The body, when it is blocks; an empty body is an empty list of
    blocks."""
    var at: BodyPos
    """Where the parts of the blocks stand."""
    var target: Optional[String]
    var dialects: List[String]
    """The dialect set of a body of items."""
    var items: Int
    """The body's items, as an index into `SModule.bodies`, or NO_BODY for
    a body of blocks."""

    def __init__(
        out self, var kind: String, kind_pos: TextPos, var name: String
    ):
        """The item `kind @name` with nothing else yet."""
        self.kind = kind^
        self.kind_pos = kind_pos
        self.exported = False
        self.nocallback = False
        self.name = name^
        self.params = List[PosDef]()
        self.param_attrs = List[List[PosAttr]]()
        self.variadic = None
        self.results = List[PosType]()
        self.result_attrs = List[List[PosAttr]]()
        self.attrs = List[PosAttr]()
        self.blocks = Body()
        self.at = BodyPos()
        self.target = None
        self.dialects = List[String]()
        self.items = NO_BODY


struct SModule(Movable):
    """`module ::= dialects? target? layout? item* locs`."""

    var target: Optional[String]
    var dialects: List[String]
    var layout: List[PosType]
    """Each entry of the data layout as written, with its position."""
    var items: List[SItem]
    var bodies: List[List[SItem]]
    """The items of each body of items, at any depth."""
    var locs: LocTable

    def __init__(out self):
        """An empty module."""
        self.target = None
        self.dialects = List[String]()
        self.layout = List[PosType]()
        self.items = List[SItem]()
        self.bodies = List[List[SItem]]()
        self.locs = LocTable()
