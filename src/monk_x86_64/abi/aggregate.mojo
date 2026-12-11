"""How System V AMD64 classifies an aggregate that passes by value: a
`byval` argument or an `sret` result (ADR-2026-11-09-1550,
`docs/decisions/x86-64-backend-abi.md#aggregates`).

The layout is read in bytes: the backend realises a memory of 8-bit units
(`lower.realise`), and `classify` raises for a layout of any other. Each eightbyte of the layout gets a class from the
fields that overlap it, merged by the psABI's rules (section 3.2.3):
equal classes stay; NO_CLASS gives way to the other; MEMORY wins; then
INTEGER; then X87 or X87UP with anything else gives MEMORY; and SSE
otherwise. A field's own classes are:

- INTEGER for an integer or a pointer, of any width;
- SSE for `f16`, `bf16`, `f32` and `f64`, as C's `_Float16`, `__bf16`,
  `float` and `double`;
- SSE then SSEUP for `f128`, as `__float128`;
- X87 then X87UP for `float(15, 64)`, as `long double`;
- INTEGER for a float of any other format, which no C type has: its
  bits are bytes, as an integer's are.

Then, as the psABI's post-merger cleanup says, an aggregate of more than
two eightbytes, one whose eightbyte is MEMORY, or one with X87UP not
after X87 passes in memory, and SSEUP not after SSE or SSEUP becomes
SSE. An argument with X87 or X87UP passes in memory too; a result of
exactly X87 then X87UP comes back in `%st0`. An eightbyte that no field
overlaps is NO_CLASS and passes in no register, as gcc and clang leave it,
and an aggregate of size 0 passes nothing.

`tests/mojo/test_x86_64_abi_aggregate.mojo` pins each case that C can
write to what gcc 16 gives the same C structure; the cases that only koan
can write, such as `i24` fields, follow the rules above.
"""

from monk_ir.dialects.core.types import FLOAT_KIND, INT_KIND, core_type
from monk_ir.dialects.core.types import field_shape
from monk_ir.ir.aggregate import Aggregate, Field
from monk_ir.registry.spec import MemEntries

comptime EIGHTBYTE: UInt64 = 8
"""The bytes of one eightbyte."""


@fieldwise_init
struct Word(Copyable, Equatable, ImplicitlyCopyable, Movable, Writable):
    """The class of one eightbyte of an aggregate, by the psABI's names."""

    var id: Int
    """Which class, in the order of the psABI's merge rules."""

    comptime NoClass = Word(0)
    """No field overlaps the eightbyte."""
    comptime Integer = Word(1)
    """It passes in a general-purpose register."""
    comptime Sse = Word(2)
    """It passes in the low half of an SSE register."""
    comptime SseUp = Word(3)
    """It passes in the high half of the SSE register before it."""
    comptime X87 = Word(4)
    """The low 64 bits of a `long double`."""
    comptime X87Up = Word(5)
    """The high 16 bits of a `long double`."""
    comptime Memory = Word(6)
    """It passes in memory, and so does the whole aggregate."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes the class's name, as a test's message shows it."""
        var names = [
            "NoClass",
            "Integer",
            "Sse",
            "SseUp",
            "X87",
            "X87Up",
            "Memory",
        ]
        writer.write(names[self.id])


def merge(a: Word, b: Word) -> Word:
    """The class of an eightbyte that two fields of the classes `a` and `b`
    overlap, by the psABI's rules in their order."""
    if a == b:
        return a
    if a == Word.NoClass:
        return b
    if b == Word.NoClass:
        return a
    if a == Word.Memory or b == Word.Memory:
        return Word.Memory
    if a == Word.Integer or b == Word.Integer:
        return Word.Integer
    if a.id >= Word.X87.id or b.id >= Word.X87.id:
        return Word.Memory
    return Word.Sse


@fieldwise_init
struct Classes(Copyable, Equatable, Movable, Writable):
    """How an aggregate passes: in memory, or each eightbyte by its class."""

    var memory: Bool
    """Whether the aggregate passes in memory."""
    var words: List[Word]
    """When it does not, the class of each eightbyte, the lowest first:
    `NoClass`, `Integer`, `Sse`, `SseUp`, or for a result `X87` then
    `X87Up`. Empty when it does."""

    @staticmethod
    def in_memory() -> Classes:
        """An aggregate that passes in memory."""
        return Classes(True, List[Word]())

    def write_to(self, mut writer: Some[Writer]):
        """Writes the classes, as a test's message shows them."""
        if self.memory:
            writer.write("Memory")
            return
        writer.write("[")
        for i in range(len(self.words)):
            if i > 0:
                writer.write(", ")
            writer.write(self.words[i])
        writer.write("]")


def field_words(f: Field) -> List[Word]:
    """The classes of the eightbytes that one value of the field's type
    takes, from its first: see the module's list."""
    var c = core_type(f.ty)
    if c and c.value().kind == FLOAT_KIND:
        var e = Int(c.value().a)
        var m = Int(c.value().b)
        if (e == 5 and m == 10) or (e == 8 and m == 7):
            return [Word.Sse]
        if (e == 8 and m == 23) or (e == 11 and m == 52):
            return [Word.Sse]
        if e == 15 and m == 112:
            return [Word.Sse, Word.SseUp]
        if e == 15 and m == 64:
            return [Word.X87, Word.X87Up]
    return [Word.Integer]


def classify(a: Aggregate, entries: MemEntries, result: Bool) raises -> Classes:
    """The classes of the aggregate `a`, whose memory the backend realises,
    as an argument, or as a result when `result` is true. Raises when a
    field's type is not one a layout may hold, which validation rules
    out."""
    var unit = entries.entry(a.memory).unit
    if unit != 8:
        raise Error(
            String(
                "the x86-64 backend passes a layout of 8-bit units by value,",
                " not @",
                a.name,
                " of ",
                unit,
                "-bit units",
            )
        )
    if a.size == 0:
        return Classes(False, List[Word]())
    if a.size > 2 * EIGHTBYTE:
        return Classes.in_memory()
    var n = Int((a.size + EIGHTBYTE - 1) // EIGHTBYTE)
    var words = List[Word](length=n, fill=Word.NoClass)
    for f in a.fields:
        var shape = field_shape(f.ty, entries, a.memory)
        if not shape:
            raise Error(
                String(
                    "a field of @",
                    a.name,
                    " is not an integer, float or pointer",
                )
            )
        var units = UInt64(shape.value()[0])
        var align = shape.value()[1]
        var step = UInt64(Field.stride(UInt128(units), align))
        var count = f.count.value() if f.count else 1
        var own = field_words(f)
        for k in range(count):
            var start = f.offset + k * step
            for byte in range(start, start + units):
                var w = Int(byte // EIGHTBYTE)
                var part = min(Int((byte - start) // EIGHTBYTE), len(own) - 1)
                words[w] = merge(words[w], own[part])
    return cleanup(words^, result)


def cleanup(var words: List[Word], result: Bool) -> Classes:
    """The psABI's post-merger cleanup of the merged classes `words`."""
    for i in range(len(words)):
        var w = words[i]
        if w == Word.Memory:
            return Classes.in_memory()
        if w == Word.X87Up and (i == 0 or words[i - 1] != Word.X87):
            return Classes.in_memory()
        if w == Word.X87 and (
            not result or i + 1 >= len(words) or words[i + 1] != Word.X87Up
        ):
            return Classes.in_memory()
        if w == Word.SseUp and (
            i == 0 or (words[i - 1] != Word.Sse and words[i - 1] != Word.SseUp)
        ):
            words[i] = Word.Sse
    return Classes(False, words^)


def fits_regs(words: List[Word], result: Bool) -> Bool:
    """Whether eightbytes of the classes `words` may pass in registers, as
    `cleanup` leaves them: each NO_CLASS, INTEGER or SSE, an SSEUP only
    after SSE or SSEUP, and for a result X87 then X87UP."""
    for i in range(len(words)):
        var w = words[i]
        if w == Word.SseUp:
            if i == 0 or (
                words[i - 1] != Word.Sse and words[i - 1] != Word.SseUp
            ):
                return False
        elif w == Word.X87:
            if not result or i + 1 >= len(words) or words[i + 1] != Word.X87Up:
                return False
        elif w == Word.X87Up:
            if not result or i == 0 or words[i - 1] != Word.X87:
                return False
        elif w == Word.Memory:
            return False
    return True
