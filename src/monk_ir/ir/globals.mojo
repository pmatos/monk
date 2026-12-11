"""Globals (`Global` in `lean/Koan/Syntax/Module.lean`,
ADR-2026-11-09-1546): the port of funk's `ir/global.rs`. A global is an item
of the core's kind `global` that names a block of units of one memory, with
its size, its alignment, its initial units, a `const` flag and its linkage.

The text writes one as
`global @msg() size(8) align(1) const units(104, 105, 0) {` and `}` on the
next line (`lean/Koan/Text/GlobalText.lean`, ADR-2026-11-19-0124):
`memory(N)` first when `N` is not 0, `size(S)` and `align(A)`, the words
`const` and `export` when they hold, then the pieces of the initializer,
`units(U, ...)`, `zeros(N)` and `addr(@s)` or `addr(@s, K)` with `K` not
0. Every number but a unit's is at most `2^64 - 1`, so it is a `UInt64`
here; a unit is any natural number, kept as its spelling.

`global` is a word of Mojo's, so the module is `globals`.
"""

from monk_ir.ir.aggregate import applied, number
from monk_ir.ir.attr import APP, INT, SYM, Attr
from monk_ir.ir.int import Integer

comptime INTERNAL = 0
"""The default linkage: the item has a module-local symbol."""
comptime EXPORTED = 1
"""The linkage written `export`: code that monk did not compile can access the item
by name."""


@fieldwise_init
struct AddrPiece(Copyable, Equatable, Movable):
    """The address of a global, defined function or external declaration of
    this table, plus an offset."""

    var sym: String
    """The target's symbol, without `@`."""
    var offset: UInt64
    """The offset from the target's start, in units of its memory."""


__union InitPiece(Copyable, Equatable, Movable):
    """A piece of a global's initializer, which fills its units in order."""

    case units(List[Integer])
    """Units given one by one, each a natural number."""
    case zeros(UInt64)
    """This many zero units."""
    case addr(AddrPiece)
    """An address and offset naming a global, defined function or external
    declaration."""


@fieldwise_init
struct Global(Copyable, Equatable, Movable):
    """A global."""

    var name: String
    """The global's symbol, without `@`. Any string."""
    var memory: UInt64
    """The memory the global lives in, by its number."""
    var size: UInt64
    """The global's size, in units of its memory."""
    var align: UInt64
    """The global's alignment, in units of its memory."""
    var constant: Bool
    """Whether the global is constant: writing it is UB."""
    var linkage: Int
    """The global's linkage, INTERNAL or EXPORTED."""
    var init: List[InitPiece]
    """The pieces of the initializer, in order."""

    def __init__(
        out self, var name: String, memory: UInt64, size: UInt64, align: UInt64
    ):
        """The internal, writable global `name` of `size` units of
        `memory`, aligned to `align`, with no initializer."""
        self.name = name^
        self.memory = memory
        self.size = size
        self.align = align
        self.constant = False
        self.linkage = INTERNAL
        self.init = List[InitPiece]()


__union GlobalFault(Copyable, Equatable, Movable):
    """Why a global's attributes do not decode, with the index of the
    attribute that does not, as `GlobalFault` gives it."""

    case header()
    """There are too few attributes for a size and an alignment."""
    case memory()
    """The first is `memory(…)` but not `memory(N)`, `N` from 1 to
    `2^64 - 1`."""
    case size(Int)
    """This one is not `size(S)`."""
    case align(Int)
    """This one is not `align(A)`."""
    case piece(Int)
    """This one is not a piece of an initializer."""


__union GlobalDecoded(Copyable, Equatable, Movable):
    """A global that its attributes write, or why they do not."""

    case ok(Global)
    case err(GlobalFault)


def decode_global(var name: String, attrs: List[Attr]) -> GlobalDecoded:
    """The global `name` that the attributes write (`Global.decodeAttrs`),
    or where and why they stop decoding."""
    var memory: UInt64 = 0
    var i = 0
    if (
        len(attrs) > 0
        and attrs[0].kind() == APP
        and attrs[0].text() == "memory"
    ):
        var n = applied(attrs[0], "memory")
        if not n or n.value() == 0:
            return GlobalDecoded.err(GlobalFault.memory())
        memory = n.value()
        i = 1
    if i + 1 >= len(attrs):
        return GlobalDecoded.err(GlobalFault.header())
    var size = applied(attrs[i], "size")
    if not size:
        return GlobalDecoded.err(GlobalFault.size(i))
    var align = applied(attrs[i + 1], "align")
    if not align:
        return GlobalDecoded.err(GlobalFault.align(i + 1))
    i += 2
    var constant = False
    if i < len(attrs) and attrs[i].is_word("const"):
        constant = True
        i += 1
    var linkage = INTERNAL
    if i < len(attrs) and attrs[i].is_word("export"):
        linkage = EXPORTED
        i += 1
    var init = List[InitPiece]()
    for k in range(i, len(attrs)):
        var p = decode_piece(attrs[k])
        if not p:
            return GlobalDecoded.err(GlobalFault.piece(k))
        init.append(p.value().copy())
    var g = Global(name^, memory, size.value(), align.value())
    g.constant = constant
    g.linkage = linkage
    g.init = init^
    return GlobalDecoded.ok(g^)


def decode_piece(a: Attr) -> Optional[InitPiece]:
    """The piece that an attribute writes (`InitPiece.decode`)."""
    if a.kind() != APP:
        return None
    var h = a.text()
    var args = a.args()
    if h == "units":
        var us = List[Integer]()
        for u in args:
            var n = u.as_integer()
            if not n or n.value().is_negative():
                return None
            us.append(n.value().copy())
        return InitPiece.units(us^)
    if h == "zeros" and len(args) == 1 and args[0].kind() == INT:
        var n = number(args[0].text())
        if not n:
            return None
        return InitPiece.zeros(n.value())
    if h == "addr" and len(args) == 1 and args[0].kind() == SYM:
        return InitPiece.addr(AddrPiece(args[0].text(), 0))
    if (
        h == "addr"
        and len(args) == 2
        and args[0].kind() == SYM
        and args[1].kind() == INT
    ):
        var k = number(args[1].text())
        if not k or k.value() == 0:
            return None
        return InitPiece.addr(AddrPiece(args[0].text(), k.value()))
    return None
