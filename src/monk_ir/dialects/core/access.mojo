"""The accesses of a memory, `load` and `store`, and the attributes they
share: the ordering, one of the words of `orderings` (`Ordering.word`
and `decodeOrdering` in `lean/Koan/Core/LoadText.lean`), an optional
`volatile` on a load or store, then `align(A)`
when the op gives an alignment (ADR-2026-11-14-2316). A store writes them
as a load does (`decodeStore` in `lean/Koan/Core/StoreText.lean`). The
port of funk's `dialects/core/access.rs`.

Validation accepts only the ordering `nonatomic`, the other orderings
being hooks for a concurrency model (ADR-2026-11-09-1542), and an
alignment that `check_align` accepts, as `alloca`'s is. Each access says
which shape it takes, how that shape names its memory, what it does to
that memory and whether it takes `align(A)`; `Access` does the rest.
`memcpy`, `memmove` and `memset` take an ordering alone
(ADR-2026-11-18-2131).
"""

from monk_ir.dialects.core.align import check_align, decode_align
from monk_ir.dialects.core.common import type_list
from monk_ir.effects import Effects, MemSet
from monk_ir.ir.attr import WORD, Attr
from monk_ir.ir.int import Integer
from monk_ir.registry.spec import OpContext, OpShape, OpTypes


def orderings() -> List[String]:
    """The orderings of an access, as words (`Ordering.word`)."""
    return [
        "nonatomic",
        "unordered",
        "monotonic",
        "acquire",
        "release",
        "acq_rel",
        "seq_cst",
    ]


struct AccessAttrs(Copyable, Movable):
    """The attributes of an access, decoded: its ordering and its
    alignment, when it writes one, and whether it is volatile."""

    var ordering: String
    """The ordering, one of the words of `orderings`."""
    var align: Optional[Integer]
    """The alignment `A` of `align(A)`, when the op gives one."""
    var is_volatile: Bool
    """Whether a scalar load or store is visible to the world."""

    def __init__(
        out self,
        var ordering: String,
        var align: Optional[Integer],
        is_volatile: Bool = False,
    ):
        self.ordering = ordering^
        self.align = align^
        self.is_volatile = is_volatile


def _volatile(attrs: List[Attr]) -> Bool:
    return len(attrs) > 1 and attrs[1].is_word("volatile")


def access_attrs(
    attrs: List[Attr], aligns: Bool, allows_volatile: Bool = False
) -> Optional[AccessAttrs]:
    """Reads the attributes of an access: its ordering and, when it `aligns`,
    its alignment, or `None` when they do not decode."""
    if len(attrs) == 0 or attrs[0].kind() != WORD:
        return None
    var ordering = attrs[0].text()
    if ordering not in orderings():
        return None
    var is_volatile = allows_volatile and _volatile(attrs)
    var start = 2 if is_volatile else 1
    if len(attrs) == start:
        return AccessAttrs(ordering^, None, is_volatile)
    if not aligns:
        return None
    var align = decode_align(List[Attr](attrs[start:]))
    if not align:
        return None
    return AccessAttrs(ordering^, align.value().copy(), is_volatile)


def check_access(op: String, ordering: String, align: Optional[Integer]) raises:
    """Checks the ordering and the alignment that the access `op` writes,
    against M1's validation (`Op.Valid` in `lean/Koan/Core/Validation.lean`)."""
    if ordering != "nonatomic":
        raise Error(
            String(
                op,
                " is nonatomic in M1, not ",
                ordering,
                ": the atomic orderings are hooks",
            )
        )
    if align:
        check_align(op, String(align.value()))


struct Access(Copyable, Movable):
    """An access of a memory: its name, the shape it takes in words, the memory
    of a shape it takes (`None` for any other), its effects given the
    memory it uses, and whether it takes `align(A)`."""

    var name: String
    """The op's name."""
    var shape: String
    """The shape the op takes, in words, for messages."""
    var memory: def(OpTypes) thin -> Optional[UInt32]
    """The memory of a shape the op takes, `None` for any other."""
    var effects_on: def(MemSet) thin -> Effects
    """The op's effects, given the memory it uses."""
    var aligns: Bool
    """Whether the op takes `align(A)`."""
    var allows_volatile: Bool
    """Whether this access admits the volatile attribute."""

    def __init__(
        out self,
        var name: String,
        var shape: String,
        memory: def(OpTypes) thin -> Optional[UInt32],
        effects_on: def(MemSet) thin -> Effects,
        aligns: Bool,
        allows_volatile: Bool = False,
    ):
        """The access `name` that takes `shape`, uses the memory that
        `memory` gives, has the effects `effects_on` gives on it, and takes
        `align(A)` when it `aligns`."""
        self.name = name^
        self.shape = shape^
        self.memory = memory
        self.effects_on = effects_on
        self.aligns = aligns
        self.allows_volatile = allows_volatile

    def decode(self, op: OpTypes) raises -> OpShape:
        """Decodes the access used at `op`, or raises why it does not
        decode."""
        if not self.memory(op):
            raise Error(
                String(
                    self.name,
                    " takes ",
                    self.shape,
                    ", not ",
                    type_list(op.operands),
                    " -> ",
                    type_list(op.results),
                )
            )
        if not access_attrs(op.attrs, self.aligns, self.allows_volatile):
            var attrs = String("an ordering")
            if self.allows_volatile:
                attrs += ", optional volatile"
            if self.aligns:
                attrs += ", then align(A) when given"
            elif not self.allows_volatile:
                attrs += " alone"
            raise Error(String(self.name, " takes ", attrs))
        return OpShape()

    def check(self, cx: OpContext, op: OpTypes) raises:
        """Checks the ordering and the alignment of the access used at
        `op`."""
        var a = access_attrs(op.attrs, self.aligns, self.allows_volatile)
        if a:
            check_access(self.name, a.value().ordering, a.value().align)

    def effects(self, op: OpTypes) -> Effects:
        """The effects of the access used at `op`, on the memory it uses."""
        var n = self.memory(op)
        var memory = MemSet.these([String(n.value())]) if n else MemSet.none()
        var effects = self.effects_on(memory)
        var a = access_attrs(op.attrs, self.aligns, self.allows_volatile)
        if a and a.value().is_volatile:
            effects.observable = True
        return effects^
