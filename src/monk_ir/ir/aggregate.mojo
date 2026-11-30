"""Aggregates' layouts (`Aggregate` in `lean/Koan/Syntax/Module.lean`,
ADR-2026-11-16-1546): the port of funk's `ir/aggregate.rs`. An aggregate is
an item of the core's kind `aggregate` that names a memory, a size, an
alignment and fields, each at an offset, all counted in the units of that
memory (ADR-2026-11-09-1550).

The text writes one as
`aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, ptr) {`
and `}` on the next line. A repeated field writes its count third:
`field(0, i24, 4)`. Every number is at most `2^64 - 1`, so it is a
`UInt64` here, and every other attribute does not decode.
"""

from monk_ir.ir.attr import APP, INT, WORD, Attr, Type


@fieldwise_init
struct Field(Copyable, Equatable, Movable):
    """A field of an aggregate's layout: its offset, its type, a scalar, and
    its count when it is a repeated field."""

    var offset: UInt64
    """The field's offset, in units of the layout's memory."""
    var ty: Type
    """The type of the field, or of each of its elements."""
    var count: Optional[UInt64]
    """The number of elements of a repeated field; `None` for one value."""

    @staticmethod
    def stride(u: UInt128, a: UInt128) -> UInt128:
        """The units from one element of a field to the next, where one
        value of its type takes `u` units aligned to `a` (`Field.place`):
        `u` rounded up to a multiple of `a`, and 0 when `a` is 0 or the
        multiple does not fit, as `roundUp` in Lean."""
        if a == 0:
            return 0
        var r = u % a
        if r == 0:
            return u
        var up = a - r
        if u > UInt128.max - up:
            return 0
        return u + up

    def extent(self, u: UInt128, a: UInt128) -> UInt128:
        """The units that the field takes, where one value of its type takes
        `u` units aligned to `a` (`Field.extent`): `u`, or for a repeated
        field its count times `u` rounded up to `a`."""
        if not self.count:
            return u
        return UInt128(self.count.value()) * Field.stride(u, a)


@fieldwise_init
struct Aggregate(Copyable, Equatable, Movable):
    """The layout of an aggregate."""

    var name: String
    """The layout's symbol, without `@`. Any string."""
    var memory: UInt64
    """The memory the layout describes, by its number."""
    var size: UInt64
    """The layout's size, in units of its memory."""
    var align: UInt64
    """The layout's alignment, in units of its memory."""
    var fields: List[Field]
    """The fields, in the order the text writes them."""

    def __init__(
        out self, var name: String, memory: UInt64, size: UInt64, align: UInt64
    ):
        """The layout `name` of `size` units of `memory`, aligned to
        `align`, with no fields."""
        self.name = name^
        self.memory = memory
        self.size = size
        self.align = align
        self.fields = List[Field]()

    def field(
        var self, offset: UInt64, var ty: Type, count: Optional[UInt64]
    ) -> Aggregate:
        """The layout with the field `ty` at `offset`, of `count` elements
        when it is repeated, after its fields."""
        self.fields.append(Field(offset, ty^, count))
        return self^

    def types(self) -> List[Type]:
        """Every type that the layout states: the type of each field
        (`Aggregate.types`)."""
        var out = List[Type]()
        for f in self.fields:
            out.append(f.ty.copy())
        return out^


__union AggregateFault(Copyable, Equatable, Movable):
    """Why an aggregate's attributes do not decode."""

    case header()
    """There are fewer than three attributes."""
    case memory()
    """The first is not `memory(N)`, `N` at most `2^64 - 1`."""
    case size()
    """The second is not `size(S)`."""
    case align()
    """The third is not `align(A)`."""
    case field(Int)
    """The field at this index, from 0, is not `field(O, T)` or
    `field(O, T, C)`."""


__union AggregateDecoded(Copyable, Equatable, Movable):
    """An aggregate's layout that its attributes write, or why they do
    not."""

    case ok(Aggregate)
    case err(AggregateFault)


def decode_aggregate[
    TypeOk: def(Type) -> Bool
](var name: String, attrs: List[Attr], type_ok: TypeOk) -> AggregateDecoded:
    """The layout `name` that the attributes write (`decodeAggregate`):
    its memory, size and alignment, then its fields, each checked whole, its
    type by `type_ok`, before the next, so the first field that does not
    decode is the one reported, as `fs.mapM decodeField` reports it."""
    if len(attrs) < 3:
        return AggregateDecoded.err(AggregateFault.header())
    var memory = applied(attrs[0], "memory")
    if not memory:
        return AggregateDecoded.err(AggregateFault.memory())
    var size = applied(attrs[1], "size")
    if not size:
        return AggregateDecoded.err(AggregateFault.size())
    var align = applied(attrs[2], "align")
    if not align:
        return AggregateDecoded.err(AggregateFault.align())
    var fields = List[Field]()
    for i in range(3, len(attrs)):
        var f = decode_field(attrs[i])
        if not f or not type_ok(f.value().ty):
            return AggregateDecoded.err(AggregateFault.field(i - 3))
        fields.append(f.value().copy())
    return AggregateDecoded.ok(
        Aggregate(name^, memory.value(), size.value(), align.value(), fields^)
    )


def applied(a: Attr, head: StringSpan) -> Optional[UInt64]:
    """The number of `head(n)`, `n` from 0 to `2^64 - 1`
    (`Aggregate.decodeNumber`)."""
    if not a.is_app(head) or a.arg_count() != 1:
        return None
    var n = a.arg(0)
    if n.kind() != INT:
        return None
    return number(n.text())


def number(digits: StringSpan) -> Optional[UInt64]:
    """An integer from 0 to `2^64 - 1`, from its canonical spelling
    (`Aggregate.number`)."""
    var b = digits.as_bytes()
    if len(b) == 0 or len(b) > 20:
        return None
    var v: UInt128 = 0
    for c in b:
        if c < 48 or c > 57:
            return None
        v = v * 10 + UInt128(c - 48)
    if v > UInt128(UInt64.max):
        return None
    return UInt64(v)


def decode_field(a: Attr) -> Optional[Field]:
    """The field that an attribute writes (`Field.decode`): its type is a
    word, or a word applied to attributes. Whether the type decodes is the
    registry's question."""
    if not a.is_app("field"):
        return None
    var n = a.arg_count()
    if n != 2 and n != 3:
        return None
    var o = a.arg(0)
    var t = a.arg(1)
    if o.kind() != INT:
        return None
    var count: Optional[UInt64] = None
    if n == 3:
        var c = a.arg(2)
        if c.kind() != INT:
            return None
        count = number(c.text())
        if not count:
            return None
    var ty: Type
    if t.kind() == WORD:
        ty = Type.word(t.text())
    elif t.kind() == APP:
        ty = Type.app(t.text(), t.args())
    else:
        return None
    var offset = number(o.text())
    if not offset:
        return None
    return Field(offset.value(), ty^, count)
