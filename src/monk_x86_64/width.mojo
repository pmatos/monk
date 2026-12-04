"""Integer widths in registers
(`docs/decisions/x86-64-backend.md#values-and-widths`,
`docs/decisions/x86-64-backend-lowering.md#lowering-i128`).

The backend holds a value of `iN`, `N` at most 64, in one 64-bit register
or stack slot: its low `N` bits are the value, and the bits above them
are unspecified. An op whose result depends only on its operands' low
bits, such as `add`, works on all 64 bits and ignores the rest. An op
that reads the bits above `N`, such as a comparison, a right shift,
`zext`, or a division at `i1`
(`docs/decisions/x86-64-backend-lowering.md#division`), first extends
those operands with `extend`. The same rule holds for the arguments a
monk function receives and the results it returns (ADR-2026-10-30-1232).

A value of `i128` is a pair of eightbytes, each 64 bits of the value with
none unspecified: the low eightbyte in one register or slot, the high one
in another (`docs/decisions/x86-64-backend-lowering.md#lowering-i128`).

A value of `f32` or `f64` is its bits, in the low 32 or 64 bits of one
slot or SSE register, the bits above unspecified, as for an `iN`
(`docs/decisions/x86-64-backend-abi.md#floats-in-sse-registers`).
`check` gives its width, 32 or 64, and `class_of` says that it passes in
SSE registers.

A value of `ptr<N>` is a 64-bit address in one register or slot, of
class INTEGER, as a C pointer is
(`docs/decisions/x86-64-backend-lowering-memory.md#pointers`). `check`
gives it `POINTER` bits whatever its memory; lowering reports a pointer
of a memory whose layout the backend does not realise where the value is
defined.
"""

from monk_ir.dialects.core.types import (
    FLOAT_KIND,
    INT_KIND,
    PTR_KIND,
    CoreType,
    core_type,
    int_width,
)
from monk_ir.ir.attr import Attr, Type

from monk_x86_64.asm import Asm, Reg


def one_register() -> List[UInt32]:
    """The widths that one 64-bit register or slot holds: `i1`, `i8`,
    `i16`, `i32` and `i64`."""
    return [1, 8, 16, 32, 64]


comptime PAIR: UInt32 = 128
"""The width that a pair of registers or slots holds: `i128`."""

comptime POINTER: UInt32 = 64
"""The bits of a pointer of every memory that the backend lowers: an
address."""

comptime NAMED = "i1, i8, i16, i32, i64, i128, f32, f64 and pointers"
"""The types that the backend lowers, as the diagnostics name them."""


def floats() -> List[Tuple[UInt32, UInt32, UInt32]]:
    """The float formats that the backend lowers, `f32` and `f64`, as
    `(e, m, bits)`."""
    return [
        (UInt32(8), UInt32(23), UInt32(32)),
        (UInt32(11), UInt32(52), UInt32(64)),
    ]


@fieldwise_init
struct Class(Copyable, Equatable, ImplicitlyCopyable, Movable, Writable):
    """How a value passes to and from a function, by System V's classes
    (`docs/decisions/x86-64-backend-abi.md#floats-in-sse-registers`)."""

    var id: Int
    """Which class: 0 for `Int`, 1 for `Pair`, 2 for `Sse`."""

    comptime Int = Class(0)
    """One eightbyte of class INTEGER: `i1` to `i64`, or a pointer."""
    comptime Pair = Class(1)
    """Two eightbytes of class INTEGER, low half first: `i128`."""
    comptime Sse = Class(2)
    """One eightbyte of class SSE: `f32` or `f64`."""

    def words(self) -> Int:
        """The eightbytes that a value of this class takes."""
        if self == Class.Pair:
            return 2
        return 1

    @staticmethod
    def int(words: Int) -> Class:
        """The class of an integer of `words` eightbytes: a pair for two, and
        one INTEGER eightbyte otherwise. The tests build classes with it."""
        if words == 2:
            return Class.Pair
        return Class.Int

    def write_to(self, mut writer: Some[Writer]):
        """Writes the class's name."""
        if self == Class.Int:
            writer.write("Int")
        elif self == Class.Pair:
            writer.write("Pair")
        else:
            writer.write("Sse")


@fieldwise_init
struct Lowered(Copyable, Movable):
    """`check` and `class_of` of a type, from one decoding of it."""

    var width: Optional[UInt32]
    """The type's width, if the backend lowers values of it."""
    var why: String
    """Why the backend does not lower values of it, when it does not."""
    var class_: Class
    """How a value of the type passes."""


def lowered(ty: Type) -> Lowered:
    """`check` and `class_of` of `ty`, from one decoding of it."""
    var t = core_type(ty)
    var width: Optional[UInt32] = None
    if t:
        var c = t.value()
        if c.kind == INT_KIND and (c.a in one_register() or c.a == PAIR):
            width = c.a
        elif c.kind == FLOAT_KIND:
            for f in floats():
                if f[0] == c.a and f[1] == c.b:
                    width = f[2]
                    break
        elif c.kind == PTR_KIND:
            width = POINTER
    var why = String()
    if not width:
        why = String("the x86-64 backend lowers ", NAMED, ", not ", ty)
    return Lowered(width, why^, core_class(t))


def check(ty: Type) raises -> UInt32:
    """The width of `ty` if the backend lowers values of it, or raises why
    not: `N` for `iN`, the bits of a float, 32 for `f32` and 64 for
    `f64`, and `POINTER` for a pointer."""
    var l = lowered(ty)
    if not l.width:
        raise Error(l.why)
    return l.width.value()


def class_of(ty: Type) -> Class:
    """The class of a value of `ty`: SSE for a float, a pair for `i128`,
    and one INTEGER eightbyte for any other type, so that a value of a type
    the backend does not lower still has a slot to name."""
    return core_class(core_type(ty))


def core_class(t: Optional[CoreType]) -> Class:
    """The class of a value of the core type `t`, or of a type that is
    not one."""
    if not t:
        return Class.Int
    var c = t.value()
    if c.kind == FLOAT_KIND:
        return Class.Sse
    if c.kind == INT_KIND and c.a == PAIR:
        return Class.Pair
    return Class.Int


def words(ty: Type) -> Int:
    """The eightbytes that a value of `ty` takes in registers, in slots and
    on the stack: two for `i128`, and one for any other type, so that a
    value of a width the backend does not lower still has a slot to name."""
    return class_of(ty).words()


@fieldwise_init
struct Ext(Copyable, Equatable, ImplicitlyCopyable, Movable):
    """How to fill the bits above a value's width."""

    var signed: Bool
    """Whether the fill copies the top bit."""

    comptime Sign = Ext(True)
    """Copy the value's top bit: the value read as a signed integer."""
    comptime Zero = Ext(False)
    """Clear them: the value read as an unsigned integer."""

    @staticmethod
    def marker(attrs: List[Attr]) -> Optional[Ext]:
        """The extension requested by a core signature attribute list."""
        if len(attrs) == 1:
            if attrs[0].is_word("sext"):
                return Ext.Sign
            if attrs[0].is_word("zext"):
                return Ext.Zero
        return None


@fieldwise_init
struct MarkedInt(Copyable, Equatable, ImplicitlyCopyable, Movable):
    """A narrow integer that has to cross the ABI with an extension."""

    var width: UInt32
    var ext: Ext

    @staticmethod
    def of_type(ty: Type, attrs: List[Attr]) -> Optional[Self]:
        var ext = Ext.marker(attrs)
        if ext:
            var width = int_width(ty)
            if width:
                var bits = width.value()
                if bits == 1 or bits == 8 or bits == 16:
                    return Self(bits, ext.value())
        return None

    def emit(self, mut asm: Asm, reg: Reg):
        extend(asm, self.ext, self.width, reg)


def extend(mut asm: Asm, ext: Ext, width: UInt32, reg: Reg):
    """Extends the `width`-bit value in the low bits of `reg` to all 64
    bits. `width` is one of `one_register()`."""
    var q = reg.q()
    var l = reg.at(32)
    if width == 64:
        return
    if width == 1:
        if ext == Ext.Sign:
            asm.ins("shlq", String("$63, ", q))
            asm.ins("sarq", String("$63, ", q))
        else:
            asm.ins("andl", String("$1, ", l))
    elif width == 32:
        if ext == Ext.Sign:
            asm.ins("movslq", String(l, ", ", q))
        else:
            asm.ins("movl", String(l, ", ", l))
    elif ext == Ext.Sign:
        var mnemonic = "movsbq" if width == 8 else "movswq"
        asm.ins(mnemonic, String(reg.at(width), ", ", q))
    else:
        var mnemonic = "movzbl" if width == 8 else "movzwl"
        asm.ins(mnemonic, String(reg.at(width), ", ", l))
