"""How the rule of a proper tail call places its arguments by System V
AMD64, aggregates that pass by value among them: the port of
`lean/Koan/Core/TailCallAggregates.lean` and of the placement in
`lean/Koan/Core/TailCallRule.lean`.

A `byval` argument passes an aggregate (#53), which System V places by the
classes of its eightbytes, as `src/monk_x86_64/abi/aggregate.mojo` computes
them. The rule reads the layout in bytes, so it classifies only a layout of
8-bit units. Each eightbyte gets a class from the fields that overlap it,
merged by the psABI's rules, and the psABI's cleanup then passes some
aggregates in memory.
"""

from monk_ir.dialects.core.types import (
    FLOAT_KIND,
    INT_KIND,
    PTR_KIND,
    core_type,
    field_shape,
)
from monk_ir.ir.aggregate import Aggregate, Field
from monk_ir.ir.attr import Type
from monk_ir.registry.spec import MemEntries

comptime GP_ARGS = 6
"""The general-purpose registers that carry integer arguments."""

comptime SSE_ARGS = 8
"""The SSE registers that carry float arguments."""

comptime NO_CLASS = 0
"""No value overlaps the eightbyte."""
comptime INTEGER = 1
"""It passes in a general-purpose register."""
comptime SSE = 2
"""It passes in the low half of an SSE register."""
comptime SSE_UP = 3
"""It passes in the high half of the SSE register before it."""
comptime X87 = 4
"""The low 64 bits of a `long double`."""
comptime X87_UP = 5
"""The high 16 bits of a `long double`."""
comptime MEMORY = 6
"""It passes in memory, and so does the whole aggregate."""

comptime NONE = -1
"""No eightbyte before the first."""


def merge(a: Int, b: Int) -> Int:
    """`Word.merge`: equal classes stay; NO_CLASS gives way; MEMORY wins;
    then INTEGER; then an x87 class with another gives MEMORY; and SSE
    otherwise."""
    if a == b:
        return a
    if a == NO_CLASS:
        return b
    if b == NO_CLASS:
        return a
    if a == MEMORY or b == MEMORY:
        return MEMORY
    if a == INTEGER or b == INTEGER:
        return INTEGER
    if a == X87 or a == X87_UP or b == X87 or b == X87_UP:
        return MEMORY
    return SSE


def field_words(ty: Type) -> List[Int]:
    """`fieldWords`: the classes of the eightbytes of one value of a core
    type, from its first."""
    var c = core_type(ty)
    if c and c.value().kind == FLOAT_KIND:
        var e = Int(c.value().a)
        var m = Int(c.value().b)
        if (
            (e == 5 and m == 10)
            or (e == 8 and m == 7)
            or (e == 8 and m == 23)
            or (e == 11 and m == 52)
        ):
            return [SSE]
        if e == 15 and m == 112:
            return [SSE, SSE_UP]
        if e == 15 and m == 64:
            return [X87, X87_UP]
    return [INTEGER]


def merge_value(
    own: List[Int], start: UInt128, units: UInt128, mut words: List[Int]
):
    """`mergeValue`: merges the classes `own` of one value of `units` bytes
    from the byte `start` into `words`; bytes past the last eightbyte
    change nothing."""
    var end = min(start + units, UInt128(8 * len(words)))
    var b = start
    while b < end:
        var part = min(Int((b - start) // 8), len(own) - 1)
        var w = Int(b // 8)
        words[w] = merge(words[w], own[part])
        b += 1


def merge_field(
    f: Field, entries: MemEntries, n: UInt64, mut words: List[Int]
) -> Bool:
    """`mergeField`: merges each value of the field `f`, at most its first
    16, into `words`; false when its type is not a core type."""
    var shape = field_shape(f.ty, entries, n)
    if not shape:
        return False
    var u = shape.value()[0]
    var step = Field.stride(u, shape.value()[1])
    var count = f.count.value() if f.count else 1
    var own = field_words(f.ty)
    for k in range(min(count, 16)):
        merge_value(own, UInt128(f.offset) + UInt128(k) * step, u, words)
    return True


def cleanup(result: Bool, words: List[Int]) -> Optional[List[Int]]:
    """`cleanup`: the psABI's cleanup of the merged classes, or none when
    the aggregate passes in memory."""
    var out = List[Int](capacity=len(words))
    var prev = NONE
    for i in range(len(words)):
        var w = words[i]
        var after = words[i + 1] if i + 1 < len(words) else NONE
        if w == MEMORY:
            return None
        if w == X87_UP and prev != X87:
            return None
        if w == X87 and (not result or after != X87_UP):
            return None
        if w == SSE_UP and prev != SSE and prev != SSE_UP:
            w = SSE
        out.append(w)
        prev = w
    return out^


def fits_regs(result: Bool, words: List[Int]) -> Bool:
    """`fitsRegs`: each eightbyte NO_CLASS, INTEGER or SSE, an SSEUP only
    after SSE or SSEUP, and for a result X87 then X87UP."""
    var prev = NONE
    for i in range(len(words)):
        var w = words[i]
        var after = words[i + 1] if i + 1 < len(words) else NONE
        if w == SSE_UP and prev != SSE and prev != SSE_UP:
            return False
        if w == X87 and (not result or after != X87_UP):
            return False
        if w == X87_UP and (not result or prev != X87):
            return False
        if w == MEMORY:
            return False
        prev = w
    return True


@fieldwise_init
struct ByValue(Copyable, Movable):
    """`ByValue`: whether an aggregate passes in memory, the class of each
    eightbyte when it does not, and its size and alignment in bytes."""

    var in_memory: Bool
    """Whether it passes in memory."""
    var words: List[Int]
    """The class of each eightbyte, when it does not."""
    var size: UInt64
    """Its size in bytes."""
    var align: UInt64
    """Its alignment in bytes."""

    def returned(self) -> Bool:
        """`ByValue.returned`: whether a result of these classes comes back
        in registers."""
        return not self.in_memory and fits_regs(True, self.words)


def classify(
    a: Aggregate, entries: MemEntries, result: Bool
) -> Optional[ByValue]:
    """`classify`: the classes of the layout `a`, or none when its memory's
    units are not 8 bits or a field's type is not a core type."""
    if entries.entry(a.memory).unit != 8:
        return None
    if a.size == 0:
        return ByValue(False, List[Int](), 0, a.align)
    if a.size > 16:
        return ByValue(True, List[Int](), a.size, a.align)
    var words = List[Int](length=Int((a.size + 7) // 8), fill=NO_CLASS)
    for f in a.fields:
        if not merge_field(f, entries, a.memory, words):
            return None
    var clean = cleanup(result, words)
    if clean:
        return ByValue(False, clean.value().copy(), a.size, a.align)
    return ByValue(True, List[Int](), a.size, a.align)


def round_up(n: UInt128, a: UInt128) -> UInt128:
    """`roundUp`: `n` rounded up to a multiple of `a`, and 0 when `a` is
    0."""
    if a == 0:
        return 0
    return (n + a - 1) // a * a


def ty_words(ty: Type) -> Int:
    """`Ty.words`: the eightbytes that a value of a core type takes; a type
    that is not one counts as two."""
    var t = core_type(ty)
    if not t:
        return 2
    var c = t.value()
    if c.kind == FLOAT_KIND:
        return max(1, (1 + Int(c.a) + Int(c.b) + 63) // 64)
    if c.kind == PTR_KIND:
        return 1
    return max(1, (Int(c.a) + 63) // 64)


@fieldwise_init
struct Place(Copyable, Movable):
    """`Place`: the registers and stack bytes taken by the arguments placed
    so far, and the alignment that the stack area needs."""

    var gp: Int
    """The general-purpose registers in use."""
    var xmm: Int
    """The SSE registers in use."""
    var stack: UInt128
    """The stack bytes taken."""
    var align: UInt128
    """The alignment of the stack area: 16, or an aggregate's larger one."""

    @staticmethod
    def of_hidden(hidden: Bool) -> Place:
        """`Place.ofHidden`: the hidden result-area pointer takes the first
        general-purpose register when the results go in memory."""
        return Place(1 if hidden else 0, 0, 0, 16)

    def at(self, gp: Int, xmm: Int, stack: UInt128) -> Place:
        """This place with other registers and stack bytes."""
        return Place(gp, xmm, stack, self.align)

    def next(self, ty: Type) -> Place:
        """`Place.next`: places one value; a type that is not a core type
        counts as 16 bytes on the stack (`Passed.other`)."""
        var t = core_type(ty)
        if not t:
            return self.at(self.gp, self.xmm, self.stack + 16)
        var c = t.value()
        if c.kind == PTR_KIND:
            if self.gp < GP_ARGS:
                return self.at(self.gp + 1, self.xmm, self.stack)
            return self.at(self.gp, self.xmm, self.stack + 8)
        var words = UInt128(8 * ty_words(ty))
        if c.kind == FLOAT_KIND:
            var w = 1 + Int(c.a) + Int(c.b)
            if w <= 128 and self.xmm < SSE_ARGS:
                return self.at(self.gp, self.xmm + 1, self.stack)
            if w <= 64:
                return self.at(self.gp, self.xmm, self.stack + 8)
            if w <= 128:
                return self.at(self.gp, self.xmm, round_up(self.stack, 16) + 16)
            return self.at(self.gp, self.xmm, self.stack + words)
        var w = Int(c.a)
        if w <= 64:
            if self.gp < GP_ARGS:
                return self.at(self.gp + 1, self.xmm, self.stack)
            return self.at(self.gp, self.xmm, self.stack + 8)
        if w <= 128:
            if self.gp + 2 <= GP_ARGS:
                return self.at(self.gp + 2, self.xmm, self.stack)
            return self.at(self.gp, self.xmm, round_up(self.stack, 16) + 16)
        return self.at(self.gp, self.xmm, self.stack + words)

    def next_by_value(self, b: ByValue) -> Place:
        """`Place.nextByValue`: places an aggregate that passes by value."""
        var gp = 0
        var sse = 0
        for w in b.words:
            if w == INTEGER:
                gp += 1
            elif w == SSE:
                sse += 1
        if b.size == 0:
            return self.copy()
        if (
            not b.in_memory
            and fits_regs(False, b.words)
            and self.gp + gp <= GP_ARGS
            and self.xmm + sse <= SSE_ARGS
        ):
            return self.at(self.gp + gp, self.xmm + sse, self.stack)
        var a = max(UInt128(b.align), 8)
        return Place(
            self.gp,
            self.xmm,
            round_up(self.stack, a) + round_up(UInt128(b.size), 8),
            max(self.align, a),
        )

    def bytes(self) -> UInt128:
        """`passedBytes`: the stack bytes, padded to the stack area's
        alignment."""
        return round_up(self.stack, self.align)
