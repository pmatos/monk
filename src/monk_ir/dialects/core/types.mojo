"""The core types (`lean/Koan/Core/Types.lean`, `Ty.decode` in
`lean/Koan/Core/TypeText.lean`, `Ty.Valid` in `lean/Koan/Core/Validation.lean`):
the port of funk's `dialects/core/types.rs`.

`iN` is written `i` and `N` in decimal with no leading zeros. A width above
`MAX_WIDTH` does not decode (N3). `i0` decodes, and validation rejects it.

`ptr<N>` is the pointer of the memory `N` (ADR-2026-11-09-1542). The default
memory's pointer, `ptr<0>`, is written `ptr`, and another memory's `ptr(N)`,
so each pointer type has one spelling: `ptr(0)` does not decode, and neither
does a memory above `MAX_MEMORY` (ADR-2026-11-11-1709).

`float<e,m>` is written by its alias when it has one, `f16`, `bf16`, `f32`,
`f64` or `f128`, and as `float(e, m)` otherwise, so each format has one
spelling: `float(8, 23)` does not decode (ADR-2026-11-11-0951). A format
wider than `MAX_WIDTH` bits in all does not decode, and validation rejects
one with fewer than 2 exponent bits or 1 mantissa bit (ADR-2026-11-09-1549).
"""

from monk_ir.dialects.core.markers import ptr_place_effects, ptr_sig_attrs
from monk_ir.effects import Effects
from monk_ir.ir.attr import INT, WORD, Attr, Type
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.module import SymbolTable
from monk_ir.registry.spec import (
    MemEntries,
    SigPlace,
    TypeCheck,
    TypeSpec,
)

comptime MAX_WIDTH: UInt32 = (1 << 24) - 1
"""The widest integer type, `i16777215`: `2^24 - 1` bits, MLIR's limit."""

comptime MAX_MEMORY: UInt32 = (1 << 24) - 1
"""The highest memory that a pointer type names, `2^24 - 1`, as LLVM bounds
its address spaces."""

comptime PTR = "ptr"
"""The head word of a pointer type: `ptr`, or `ptr(N)`."""

comptime FLOAT = "float"
"""The head word of a float format without a name: `float(e, m)`."""


def ext_markers() -> List[String]:
    """The extension markers that a narrow integer may carry in a function's
    signature (ADR-2026-11-09-1547)."""
    return ["sext", "zext"]


comptime INT_KIND = 0
"""`iN`, a bitvector of `N` bits."""
comptime FLOAT_KIND = 1
"""`float<e,m>`, with `e` exponent bits and `m` explicit mantissa bits."""
comptime PTR_KIND = 2
"""`ptr<N>`, a pointer into the memory `N`."""


@fieldwise_init
struct CoreType(Copyable, Equatable, ImplicitlyCopyable, Movable):
    """A core type, decoded: its kind, and its width, its format or its
    memory."""

    var kind: Int
    """INT_KIND, FLOAT_KIND or PTR_KIND."""
    var a: UInt32
    """The width of `iN`, the exponent bits of a float, or the memory of a
    pointer."""
    var b: UInt32
    """The explicit mantissa bits of a float; 0 for the others."""

    @staticmethod
    def int(w: UInt32) -> CoreType:
        """`iN` with `N = w`."""
        return CoreType(INT_KIND, w, 0)

    @staticmethod
    def float(e: UInt32, m: UInt32) -> CoreType:
        """`float<e,m>`."""
        return CoreType(FLOAT_KIND, e, m)

    @staticmethod
    def ptr(n: UInt32) -> CoreType:
        """`ptr<N>` with `N = n`."""
        return CoreType(PTR_KIND, n, 0)


def float_aliases() -> List[Tuple[String, UInt32, UInt32]]:
    """The float formats with a name of their own, as `(name, e, m)`."""
    return [
        (String("f16"), UInt32(5), UInt32(10)),
        (String("bf16"), UInt32(8), UInt32(7)),
        (String("f32"), UInt32(8), UInt32(23)),
        (String("f64"), UInt32(11), UInt32(52)),
        (String("f128"), UInt32(15), UInt32(112)),
    ]


def int_type(width: UInt32) -> Type:
    """The type `iN` with `N = width`."""
    return Type.word(String("i", width))


def ptr_type(memory: UInt32) -> Type:
    """The type `ptr<N>` with `N = memory`: `ptr` for the default memory,
    and `ptr(N)` for another."""
    if memory == 0:
        return Type.word(PTR)
    return Type.app(PTR, [Attr.int(Int128(memory))])


def alias(e: UInt32, m: UInt32) -> Optional[String]:
    """The alias of the format `float<e,m>`, if it has one."""
    for a in float_aliases():
        if a[1] == e and a[2] == m:
            return a[0]
    return None


def float_type(e: UInt32, m: UInt32) -> Type:
    """The type `float<e,m>`, written by its alias when it has one."""
    var name = alias(e, m)
    if name:
        return Type.word(name.value())
    return Type.app(FLOAT, [Attr.int(Int128(e)), Attr.int(Int128(m))])


def core_type(ty: Type) -> Optional[CoreType]:
    """The core type that `ty` writes, if it decodes as one."""
    var d = decode(ty)
    if not d:
        return None
    return d.value().ok


def int_width(ty: Type) -> Optional[UInt32]:
    """The width of `ty` if it is `iN`."""
    var c = core_type(ty)
    if not c or c.value().kind != INT_KIND:
        return None
    return c.value().a


def float_format(ty: Type) -> Optional[Tuple[UInt32, UInt32]]:
    """The format `(e, m)` of `ty` if it is `float<e,m>`."""
    var c = core_type(ty)
    if not c or c.value().kind != FLOAT_KIND:
        return None
    return (c.value().a, c.value().b)


@fieldwise_init
struct Decoded(Copyable, Movable):
    """A core type, or why a type that looks like one is not written as the
    spec requires."""

    var ok: Optional[CoreType]
    var err: String

    @staticmethod
    def good(t: CoreType) -> Optional[Decoded]:
        return Decoded(t, String())

    @staticmethod
    def bad(var why: String) -> Optional[Decoded]:
        return Decoded(None, why^)


def parse_u32(digits: StringSpan) -> Optional[UInt32]:
    """The number that canonical decimal `digits` write, if it fits a
    `UInt32`."""
    var b = digits.as_bytes()
    if len(b) == 0 or len(b) > 10:
        return None
    var v: UInt64 = 0
    for c in b:
        if c < 48 or c > 57:
            return None
        v = v * 10 + UInt64(c - 48)
    if v > UInt64(UInt32.max):
        return None
    return UInt32(v)


def decode(ty: Type) -> Optional[Decoded]:
    """`None` when `ty` is not a core type; an error when it looks like
    `iN` or `float(e, m)` but is not written as the spec requires."""
    if ty.args:
        if ty.name == FLOAT:
            return decode_float(ty.args.value())
        if ty.name == PTR:
            return decode_ptr(ty.args.value())
        return None
    if ty.name == PTR:
        return Decoded.good(CoreType.ptr(0))
    if not ty.name.startswith("i"):
        for a in float_aliases():
            if a[0] == ty.name:
                return Decoded.good(CoreType.float(a[1], a[2]))
        return None
    var digits = ty.name[byte=1:]
    if digits.byte_length() == 0:
        return None
    for c in digits.as_bytes():
        if c < 48 or c > 57:
            return None
    if digits.byte_length() > 1 and digits.startswith("0"):
        return Decoded.bad(
            String("the width of ", ty.name, " has a leading zero")
        )
    var w = parse_u32(digits)
    if w and w.value() <= MAX_WIDTH:
        return Decoded.good(CoreType.int(w.value()))
    return Decoded.bad(
        String("the width of ", ty.name, " is above the limit ", MAX_WIDTH)
    )


def decode_float(args: List[Attr]) -> Optional[Decoded]:
    """`float(e, m)`: two integers, each at least 0, `1 + e + m` at most
    `MAX_WIDTH`, and no alias for the format. `None` when the arguments are
    not two integers."""
    if len(args) != 2 or args[0].kind() != INT or args[1].kind() != INT:
        return None
    var es = args[0].text()
    var ms = args[1].text()
    var shown = String(FLOAT, "(", es, ", ", ms, ")")
    if es.startswith("-") or ms.startswith("-"):
        return Decoded.bad(String(shown, " has a negative number of bits"))
    var e = parse_u32(es)
    var m = parse_u32(ms)
    if (
        not e
        or not m
        or e.value() > MAX_WIDTH
        or m.value() > MAX_WIDTH
        or 1 + e.value() + m.value() > MAX_WIDTH
    ):
        return Decoded.bad(String(shown, " is wider than ", MAX_WIDTH, " bits"))
    var name = alias(e.value(), m.value())
    if name:
        return Decoded.bad(String(shown, " is written ", name.value()))
    return Decoded.good(CoreType.float(e.value(), m.value()))


def decode_ptr(args: List[Attr]) -> Optional[Decoded]:
    """`ptr(N)`: one integer, from 1 to `MAX_MEMORY`. `None` when the
    arguments are not one integer."""
    if len(args) != 1 or args[0].kind() != INT:
        return None
    var ns = args[0].text()
    var shown = String(PTR, "(", ns, ")")
    var n = parse_u32(ns)
    if n and n.value() == 0:
        return Decoded.bad(String(shown, " is written ", PTR))
    if n and n.value() <= MAX_MEMORY:
        return Decoded.good(CoreType.ptr(n.value()))
    return Decoded.bad(
        String(shown, " names no memory: memories run from 0 to ", MAX_MEMORY)
    )


def check(ty: Type) -> Optional[TypeCheck]:
    """What the core says about `ty`."""
    var d = decode(ty)
    if not d:
        return None
    if not d.value().ok:
        return TypeCheck.malformed(d.value().err)
    var t = d.value().ok.value()
    if t.kind == INT_KIND and t.a == 0:
        return TypeCheck.invalid("i0 is not a type: widths start at 1")
    if t.kind == FLOAT_KIND and (t.a < 2 or t.b < 1):
        return TypeCheck.invalid(
            String(
                ty,
                " is not a float format: it needs at least 2 exponent bits",
                " and 1 mantissa bit",
            )
        )
    return TypeCheck.valid()


def sig_attrs(
    ty: Type, attrs: List[Attr], place: SigPlace, symbols: SymbolTable
) -> Bool:
    """`Core.Ty.sigAttrsAllowed` (`lean/Koan/Core/SigAttrs.lean`): an
    integer narrower than 32 bits may carry one extension marker, `sext` or
    `zext`, which says how a caller or a callee outside monk extends it
    (ADR-2026-11-09-1547); a pointer may carry `byval(@L)` on a parameter
    or `sret(@L)` on a function's only result, for a layout `@L` of the
    table over its memory (#53, `markers.mojo`); no other type carries any
    attribute."""
    if len(attrs) == 0:
        return True
    var m = memory(ty)
    if m:
        return ptr_sig_attrs(m.value(), attrs, place, symbols)
    if len(attrs) != 1 or attrs[0].kind() != WORD:
        return False
    var w = int_width(ty)
    return Bool(w) and w.value() < 32 and attrs[0].text() in ext_markers()


def place_effects(ty: Type, attrs: List[Attr]) -> Effects:
    """`Core.placeEffects`: the effects of a place of a signature of type
    `ty` with the attributes `attrs`, which only a marked pointer has."""
    var m = memory(ty)
    if m:
        return ptr_place_effects(m.value(), attrs)
    return Effects.pure()


def memory(ty: Type) -> Optional[UInt32]:
    """The memory of a core pointer type."""
    if ty.name != PTR:
        return None
    var c = core_type(ty)
    if not c or c.value().kind != PTR_KIND:
        return None
    return c.value().a


def units_of(layout: MemLayout, w: UInt32) -> UInt128:
    """The units that `w` bits take in the memory of `layout`."""
    if layout.unit == 0:
        return 0
    return UInt128((UInt64(w) + UInt64(layout.unit) - 1) // UInt64(layout.unit))


def next_power_of_two(u: UInt128) -> UInt128:
    """The least power of two that is at least `u`; 1 for 0."""
    var p: UInt128 = 1
    while p < u:
        p <<= 1
    return p


def field_shape(
    ty: Type, entries: MemEntries, n: UInt64
) -> Optional[Tuple[UInt128, UInt128]]:
    """`Core.Ty.fieldShape`: an integer, a float or a pointer takes the
    units of its bits, a float those of its `1 + e + m` bits, aligned to the
    least power of two that is at least those units, but a pointer of the
    memory `n` itself to the alignment that its entry gives its
    pointers."""
    var c = core_type(ty)
    if not c:
        return None
    var t = c.value()
    var layout = entries.entry(n)
    var bits: UInt32
    if t.kind == INT_KIND:
        bits = t.a
    elif t.kind == FLOAT_KIND:
        bits = 1 + t.a + t.b
    elif UInt64(t.a) == n:
        # In its own memory a pointer is aligned as the entry aligns its
        # pointers, whose units are then these.
        return (units_of(layout, layout.pointer), UInt128(layout.alignment()))
    else:
        bits = entries.entry(UInt64(t.a)).pointer
    var u = units_of(layout, bits)
    return (u, next_power_of_two(u))


def core_types() -> TypeSpec:
    """The core dialect's types."""
    return (
        TypeSpec(check)
        .with_sig_attrs(sig_attrs)
        .with_place_effects(place_effects)
        .with_memory(memory)
        .with_field_shape(field_shape)
    )
