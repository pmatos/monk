"""A module's data layout (`lean/Koan/Syntax/Layout.lean`): its memories,
each with the width of its unit, the width of its pointers, its byte order,
its pointers' alignment and whether it is non-integral
(ADR-2026-11-12-1821). The port of funk's `ir/layout.rs`.

The text writes the layout on one line after the dialect set:
`layout memory(1, unit(16), pointer(32), little, align(4), nonintegral)`.
Each entry is `memory(N, unit(U), pointer(P), O)`, then `align(A)` when
the entry gives an alignment and `nonintegral` when the memory is
non-integral, in that order. Every other attribute does not decode, and
neither does a number above `LIMIT`. A module with no line has the empty
layout: memory 0 alone, with `MemLayout.default()`.
"""

from monk_ir.ir.attr import APP, INT, WORD, Attr, Type

comptime LITTLE = 0
"""The least significant unit first, at the lowest offset."""
comptime BIG = 1
"""The most significant unit first. M1's validation rejects it."""

comptime MEMORY = "memory"
comptime UNIT = "unit"
comptime POINTER = "pointer"
comptime ALIGN = "align"
comptime NON_INTEGRAL = "nonintegral"

comptime LIMIT: UInt32 = (1 << 24) - 1
"""The largest number that an entry gives: a memory, a width or an
alignment, `2^24 - 1`."""


def order_word(order: Int) -> String:
    """The word that writes the byte order `order`."""
    return "little" if order == LITTLE else "big"


def decode_order(w: StringSpan) -> Optional[Int]:
    """The byte order that the word `w` writes."""
    if w == "little":
        return LITTLE
    if w == "big":
        return BIG
    return None


def valid_align(a: UInt32) -> Bool:
    """Whether `a` is an alignment that validation accepts: a power of two
    no larger than `LIMIT`, for an entry, an `alloca`, a `load` or a
    `store`."""
    return a != 0 and a & (a - 1) == 0 and a <= LIMIT


@fieldwise_init
struct MemLayout(Copyable, Equatable, Movable, Writable):
    """The entry of the data layout for one memory."""

    var mem: UInt32
    """The memory's number, `N` in `ptr<N>`."""
    var unit: UInt32
    """The width of the memory's unit of addressing, in bits."""
    var pointer: UInt32
    """The width of the memory's pointers, in bits."""
    var order: Int
    """The memory's byte order, LITTLE or BIG."""
    var align: Optional[UInt32]
    """The alignment of the memory's pointers, in units, when the entry
    gives one; `None` is their natural alignment."""
    var non_integral: Bool
    """Whether the memory is non-integral, as LLVM's `ni:`: its pointers
    never become integers."""

    @staticmethod
    def default() -> MemLayout:
        """The default memory's entry when the layout does not declare it."""
        return MemLayout(0, 8, 64, LITTLE, None, False)

    def bits_units(self, w: UInt32) -> UInt32:
        """The units that `w` bits take in the memory: `w` over the unit's
        width, rounded up, and 0 for a unit of 0 bits
        (`MemLayout.bitsUnits`)."""
        if self.unit == 0:
            return 0
        return UInt32((UInt64(w) + UInt64(self.unit) - 1) // UInt64(self.unit))

    def pointer_units(self) -> UInt32:
        """The units that a pointer of the memory takes: its width over the
        unit's, rounded up, and 0 for a unit of 0 bits, as in Lean."""
        return self.bits_units(self.pointer)

    def alignment(self) -> UInt64:
        """The alignment of the memory's pointers, in units: the entry's
        own, or the natural one, the least power of two that is at least the
        units a pointer takes. It is a `UInt64` so that the natural
        alignment of an entry that validation rejects, with up to
        `UInt32.max` units, cannot overflow."""
        if self.align:
            return UInt64(self.align.value())
        var units = UInt64(self.pointer_units())
        var p: UInt64 = 1
        while p < units:
            p <<= 1
        return p

    def to_type(self) -> Type:
        """How the entry is written, as a type of the grammar."""
        var args: List[Attr] = [
            Attr.int(Int128(self.mem)),
            Attr.app(UNIT, [Attr.int(Int128(self.unit))]),
            Attr.app(POINTER, [Attr.int(Int128(self.pointer))]),
            Attr.word(order_word(self.order)),
        ]
        if self.align:
            args.append(Attr.app(ALIGN, [Attr.int(Int128(self.align.value()))]))
        if self.non_integral:
            args.append(Attr.word(NON_INTEGRAL))
        return Type.app(MEMORY, args^)

    @staticmethod
    def decode(ty: Type) -> Optional[MemLayout]:
        """The entry that `ty` writes, if it writes one
        (`MemLayout.decode`)."""
        if ty.name != MEMORY or not ty.args:
            return None
        ref args = ty.args.value()
        if len(args) < 4 or len(args) > 6:
            return None
        if args[0].kind() != INT or args[3].kind() != WORD:
            return None
        var align: Optional[UInt32] = None
        var non_integral = False
        if len(args) == 5:
            if args[4].is_word(NON_INTEGRAL):
                non_integral = True
            else:
                align = applied(args[4], ALIGN)
                if not align:
                    return None
        elif len(args) == 6:
            if not args[5].is_word(NON_INTEGRAL):
                return None
            align = applied(args[4], ALIGN)
            if not align:
                return None
            non_integral = True
        var mem = number(args[0].text())
        var unit = applied(args[1], UNIT)
        var pointer = applied(args[2], POINTER)
        var order = decode_order(args[3].text())
        if not mem or not unit or not pointer or not order:
            return None
        return MemLayout(
            mem.value(),
            unit.value(),
            pointer.value(),
            order.value(),
            align,
            non_integral,
        )

    def write_to(self, mut writer: Some[Writer]):
        """Writes the entry as the text does."""
        writer.write(self.to_type())


def number(digits: StringSpan) -> Optional[UInt32]:
    """The number that an integer of an entry writes: one from 0 to the
    limit."""
    var b = digits.as_bytes()
    if len(b) == 0 or len(b) > 8:
        return None
    var v: UInt32 = 0
    for c in b:
        if c < 48 or c > 57:
            return None
        v = v * 10 + UInt32(c - 48)
    if v > LIMIT:
        return None
    return v


def applied(a: Attr, head: StringSpan) -> Optional[UInt32]:
    """The number of `head(n)`."""
    if not a.is_app(head) or a.arg_count() != 1:
        return None
    var n = a.arg(0)
    if n.kind() != INT:
        return None
    return number(n.text())


def memory(layout: List[MemLayout], n: UInt32) -> Optional[MemLayout]:
    """The entry of memory `n` in `layout`: the first it declares for `n`,
    or the default for memory 0 (`DataLayout.memory?`)."""
    for e in layout:
        if e.mem == n:
            return e.copy()
    if n == 0:
        return MemLayout.default()
    return None
