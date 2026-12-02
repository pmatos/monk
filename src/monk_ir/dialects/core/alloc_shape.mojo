"""The shape of an allocation: the attributes that `alloca` writes after its
kind, and that `gpu.work_group_alloca` writes with no kind (`decodeAlloca` in
`lean/Koan/Core/AllocaText.lean`, `decodeAlloc` in `lean/Koan/Gpu/Text.lean`,
their rules in `Core.Op.Valid` and `Gpu.Op.Valid`): the port of funk's
`dialects/core/alloc_shape.rs`.

The shape is, in order: the type, written as a type is and read with no
bound on its width, format or memory; the count, an integer that is not
negative and not 1, written only when it is not 1; and `align(A)`, with `A`
not negative, written only when the op gives an alignment. Validation
accepts a count of at least 1, an alignment that `check_align` accepts, and
a valid type: an integer, a pointer, or a float, which takes the units of
its bits. Both ops take a float: `alloca` by the human's ruling of
2026-11-15 on pmatos/funk#397 (pmatos/funk#264), and `gpu.work_group_alloca` by that of 2026-11-18
on pmatos/funk#432.
"""

from monk_ir.dialects.core.align import check_align, decode_align
from monk_ir.dialects.core.types import (
    MAX_MEMORY,
    MAX_WIDTH,
    PTR_KIND,
    CoreType,
    alias,
    float_aliases,
    parse_u32,
    ptr_type,
)
from monk_ir.ir.attr import INT, WORD, Attr, Type
from monk_ir.ir.int import Integer


@fieldwise_init
struct FloatDigits(Copyable, Equatable, Movable):
    """The digits of a float format's exponent and mantissa bits."""

    var e: Integer
    """The exponent bits."""
    var m: Integer
    """The explicit mantissa bits."""


__union AnyType(Copyable, Equatable, Movable):
    """The type an allocation carries, read with no bound (`Ty.decodeAny`):
    `iN` with its digits, a float format with the digits of its exponent and
    mantissa bits, or a pointer of a memory, with the memory's digits."""

    case int(Integer)
    """`iN`, with the digits of `N`."""
    case float(FloatDigits)
    """A float format, with the digits of its bits."""
    case ptr(Integer)
    """A pointer, with the digits of its memory."""


def nonneg(i: Integer) -> Bool:
    """An integer not negative, from its canonical spelling."""
    return not i.is_negative()


def small(i: Integer) -> Optional[UInt32]:
    """The number that `i` spells, when it fits in 32 bits."""
    return parse_u32(i.text)


def valid_memory(n: Integer) -> Optional[UInt32]:
    """The memory of a pointer type, when it is at most `MAX_MEMORY`."""
    var m = small(n)
    if m and m.value() <= MAX_MEMORY:
        return m
    return None


def valid(t: AnyType) -> Optional[CoreType]:
    """The core type that `t` is when it is valid (`Ty.Valid`): `iN` with
    `1 <= N <= MAX_WIDTH`, `float<e,m>` with `e >= 2`, `m >= 1` and
    `1 + e + m <= MAX_WIDTH`, or `ptr<N>` with `N <= MAX_MEMORY`."""
    match t:
        case .int(w):
            var n = small(w)
            if n and n.value() >= 1 and n.value() <= MAX_WIDTH:
                return CoreType.int(n.value())
            return None
        case .float(f):
            var e = small(f.e)
            var m = small(f.m)
            if not e or not m:
                return None
            if (
                e.value() >= 2
                and m.value() >= 1
                and UInt64(e.value()) + UInt64(m.value()) < UInt64(MAX_WIDTH)
            ):
                return CoreType.float(e.value(), m.value())
            return None
        case .ptr(n):
            var v = valid_memory(n)
            if v:
                return CoreType.ptr(v.value())
            return None


def decode_any(a: Attr) -> Optional[AnyType]:
    """Reads a core type as the spec writes it, with no bound on a width, a
    format or a memory, or `None` when the attribute is not one."""
    if a.is_word("ptr"):
        return AnyType.ptr(Integer.from_i128(0))
    if a.kind() == WORD:
        var w = a.text()
        if w.startswith("i"):
            var i = Integer.parse(w[byte=1:])
            if i and nonneg(i.value()):
                return AnyType.int(i.value().copy())
            return None
        for f in float_aliases():
            if f[0] == w:
                return AnyType.float(
                    FloatDigits(
                        Integer.from_i128(Int128(f[1])),
                        Integer.from_i128(Int128(f[2])),
                    )
                )
        return None
    if a.is_app("float"):
        if a.arg_count() != 2:
            return None
        var e = a.arg(0).as_integer()
        var m = a.arg(1).as_integer()
        if not e or not m or not nonneg(e.value()) or not nonneg(m.value()):
            return None
        var se = small(e.value())
        var sm = small(m.value())
        if se and sm and alias(se.value(), sm.value()):
            return None
        return AnyType.float(FloatDigits(e.value().copy(), m.value().copy()))
    if a.is_app("ptr"):
        if a.arg_count() != 1:
            return None
        var n = a.arg(0).as_integer()
        if not n or not nonneg(n.value()) or n.value().text == "0":
            return None
        return AnyType.ptr(n.value().copy())
    return None


@fieldwise_init
struct Shape(Copyable, Movable):
    """The attributes of an allocation after its kind: its type, its count
    and its alignment."""

    var ty: AnyType
    """The type it carries, read with no bound."""
    var count: Optional[Integer]
    """The count, when it is written."""
    var align: Optional[Integer]
    """The alignment, when it is written."""

    def element(self) -> Optional[CoreType]:
        """The type of its values, when that type is valid."""
        return valid(self.ty)


def shape(attrs: List[Attr]) -> Optional[Shape]:
    """Reads the attributes of an allocation after its kind, or `None` when
    they do not decode."""
    if len(attrs) == 0:
        return None
    var ty = decode_any(attrs[0])
    if not ty:
        return None
    var count: Optional[Integer] = None
    var start = 1
    if len(attrs) > 1 and attrs[1].kind() == INT:
        var c = Integer(attrs[1].text())
        if not nonneg(c) or c.text == "1":
            return None
        count = c^
        start = 2
    var align = decode_align(List[Attr](attrs[start:]))
    if not align:
        return None
    return Shape(ty.value().copy(), count^, align.value().copy())


def shape_decodes(attrs: List[Attr]) -> Bool:
    """Whether the attributes of an allocation after its kind decode."""
    return Bool(shape(attrs))


def check_work_group_shape(op: String, attrs: List[Attr]) raises:
    """The rules of a work-group allocation, the op `op` whose attributes are
    `attrs`: those of `alloca`'s shape, a float element included
    (`Gpu.Op.Valid`; the human's ruling of 2026-11-18 on pmatos/funk#432). Attributes
    that do not decode break no rule here: decoding reports them."""
    var p = shape(attrs)
    if p:
        check_shape_of(op, p.value())


def written(t: AnyType) -> String:
    """The type an allocation carries, as it is written."""
    match t:
        case .int(w):
            return String("i", w.text)
        case .float(f):
            var e = small(f.e)
            var m = small(f.m)
            if e and m:
                var name = alias(e.value(), m.value())
                if name:
                    return name.value()
            return String("float(", f.e.text, ", ", f.m.text, ")")
        case .ptr(n):
            if n.text == "0":
                return "ptr"
            return String("ptr(", n.text, ")")


def check_shape_of(op: String, p: Shape) raises:
    """The rules of an allocation beyond its kind, on its decoded shape: at
    least one value, an alignment that `check_align` accepts, and a valid
    type (`Core.Op.Valid`)."""
    if p.count and p.count.value().text == "0":
        raise Error(String(op, " allocates at least one value, not 0"))
    if p.align:
        check_align(op, p.align.value().text)
    if p.element():
        return
    var kind: String
    match p.ty:
        case .int(_):
            kind = "integer"
        case .float(_):
            kind = "float"
        case .ptr(_):
            kind = "pointer"
    raise Error(
        String(
            op,
            " allocates a valid ",
            kind,
            " type, not ",
            written(p.ty),
        )
    )


def shape_attr_types(attrs: List[Attr]) -> List[Type]:
    """The type that an allocation whose attributes after its kind are
    `attrs` allocates values of, when that is a valid pointer type, whose
    memory the data layout must declare (`Core.Op.attrTypes`,
    `Gpu.Op.attrTypes`). An integer or float type names no memory, and a
    type that is not valid breaks the op's own rule."""
    var p = shape(attrs)
    if p:
        return shape_types(p.value())
    return List[Type]()


def shape_types(p: Shape) -> List[Type]:
    """The type that a decoded shape allocates values of, when that is a
    valid pointer type."""
    var e = p.element()
    if e and e.value().kind == PTR_KIND:
        return [ptr_type(e.value().a)]
    return List[Type]()


def float_attr(e: Int128, m: Int128) -> Attr:
    """The attribute `float(e, m)`, for the tests of the dialect's ops."""
    return Attr.app("float", [Attr.int(e), Attr.int(m)])
