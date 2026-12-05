"""Where System V AMD64 passes the arguments of a call: an integer in the
six argument registers, a float in the eight SSE registers, then on the
stack (ADR-2026-10-30-1232,
`docs/decisions/x86-64-backend-abi.md#arguments`,
`docs/decisions/x86-64-backend-abi.md#floats-in-sse-registers`).

An argument of one eightbyte, `i1` to `i64`, takes the next free
register, or else the next eightbyte of the stack. An `i128` takes the
next two registers when both are free. Otherwise it goes on the stack
whole, at the next offset that is a multiple of 16, and the register
left free, if any, goes to a later argument of one eightbyte. The stack
area is padded to a multiple of 16, so `%rsp` stays 16-byte aligned at
the call. gcc and clang lay out `__int128` arguments the same way.

An `f32` or `f64` argument is of class SSE: it takes the next free one
of `%xmm0` to `%xmm7`, which integers do not use, or else the next
eightbyte of the stack, in the order of the arguments, as C passes a
`float` or a `double`.

When a call's results go in memory, the address of the result area is
its first argument, of one eightbyte (ADR-2026-10-30-1232), as C passes
the address of a structure it returns in memory. The list that this
layout reads then starts with it (`abi.passed`), so it takes `%rdi`
and every argument after it moves along: an `i128` that would have had
`%r8` and `%r9` goes on the stack.

An aggregate that passes by value, a `byval` argument (ADR-2026-11-09-1550),
passes by its classes (`abi.aggregate`). Each INTEGER eightbyte takes the
next free register, each SSE eightbyte the next free SSE register, an SSEUP
eightbyte the high half of the SSE register before it, and a NO_CLASS
eightbyte none, when all of them fit. Otherwise, and when its classes say
memory or hold X87, it is copied onto the stack whole, in as many eightbytes as cover
its size, at the next offset that is a multiple of its alignment and of 8,
and the registers left free go to later arguments, as for an `i128`. The
stack area is then aligned to the largest alignment of an aggregate on it.
An aggregate of size 0 passes nothing. gcc lays out C structures the same
way (`docs/decisions/x86-64-backend-abi.md#aggregates`).

The caller (`abi.call`) and the callee's prologue (`lower.module.func`)
read this one layout. Stack accounting uses the caller's emitted byte count.
"""

from monk_x86_64.abi.aggregate import Classes, Word, fits_regs
from monk_x86_64.abi.regs import arg_regs
from monk_x86_64.asm import Reg
from monk_x86_64.width import Class

comptime SSE_ARGS: UInt8 = 8
"""The SSE registers that carry the first eight float arguments."""


__union Loc(Copyable, Equatable, Movable, Writable):
    """Where one eightbyte of an argument passes."""

    case reg(Reg)
    """In a general-purpose register."""
    case xmm(UInt8)
    """In the SSE register `%xmmN`."""
    case stack(Int)
    """On the stack, this many bytes above `%rsp` at the call."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes the place, as a test's message shows it."""
        match self:
            case .reg(r):
                writer.write("Reg(", r, ")")
            case .xmm(n):
                writer.write("Xmm(", n, ")")
            case .stack(at):
                writer.write("Stack(", at, ")")


@fieldwise_init
struct Layout(Copyable, Equatable, Movable):
    """Where the arguments of a call pass."""

    var args: List[List[Loc]]
    """For each argument in order, where each of its eightbytes passes, the
    low one first."""
    var stack: Int
    """The bytes of the stack that the arguments take, padding included: a
    multiple of 16."""


def next_multiple_of(x: Int, m: Int) -> Int:
    """The least multiple of `m` that is at least `x`."""
    return (x + m - 1) // m * m


@fieldwise_init
struct ByValue(Copyable, Equatable, Movable):
    """An aggregate that passes by value: its classes, and its layout's size
    and alignment in bytes."""

    var classes: Classes
    """How it passes, from `aggregate.classify`."""
    var size: Int
    """Its size in bytes."""
    var align: Int
    """Its alignment in bytes."""


__union Shape(Copyable, Equatable, Movable):
    """What one argument of a call is."""

    case scalar(Class)
    """A value of this class."""
    case aggregate(ByValue)
    """An aggregate that passes by value."""


@fieldwise_init
struct Placement(Copyable, Equatable, Movable):
    """Where the arguments of a call pass, aggregates among them."""

    var args: List[List[Optional[Loc]]]
    """For each argument in order, where each of its eightbytes passes, the
    low one first: none for a NO_CLASS eightbyte of an aggregate in
    registers."""
    var stack: Int
    """The bytes of the stack that the arguments take, padding included: a
    multiple of `align`."""
    var align: Int
    """The alignment the stack area needs at the call: 16, or more for an
    aggregate of a larger alignment on the stack."""


def needs(words: List[Word]) -> Tuple[Int, UInt8]:
    """The general-purpose and SSE registers that eightbytes of the classes
    `words` take."""
    var gp = 0
    var sse: UInt8 = 0
    for w in words:
        if w == Word.Integer:
            gp += 1
        elif w == Word.Sse:
            sse += 1
    return (gp, sse)


def place(shapes: List[Shape]) -> Placement:
    """The placement of arguments of the shapes `shapes`, in order."""
    var regs = arg_regs()
    var next = 0
    var xmm: UInt8 = 0
    var stack = 0
    var align = 16
    var args = List[List[Optional[Loc]]](capacity=len(shapes))
    for shape in shapes:
        var locs = List[Optional[Loc]]()
        if case .scalar(c) = shape:
            var n = c.words()
            if c == Class.Sse:
                if xmm < SSE_ARGS:
                    locs.append(Loc.xmm(xmm))
                    xmm += 1
                else:
                    locs.append(Loc.stack(stack))
                    stack += 8
            elif next + n <= len(regs):
                for k in range(next, next + n):
                    locs.append(Loc.reg(regs[k]))
                next += n
            else:
                if n == 2:
                    stack = next_multiple_of(stack, 16)
                for k in range(n):
                    locs.append(Loc.stack(stack + 8 * k))
                stack += 8 * n
        elif case .aggregate(a) = shape:
            var c = a.classes.copy()
            var gp, sse = needs(c.words)
            if a.size == 0:
                pass
            elif (
                not c.memory
                and fits_regs(c.words, False)
                and next + gp <= len(regs)
                and xmm + sse <= SSE_ARGS
            ):
                for w in c.words:
                    if w == Word.Integer:
                        locs.append(Loc.reg(regs[next]))
                        next += 1
                    elif w == Word.Sse:
                        locs.append(Loc.xmm(xmm))
                        xmm += 1
                    elif w == Word.SseUp:
                        locs.append(Loc.xmm(xmm - 1))
                    elif w == Word.NoClass:
                        locs.append(None)
            else:
                var at = max(a.align, 8)
                stack = next_multiple_of(stack, at)
                align = max(align, at)
                for k in range(next_multiple_of(a.size, 8) // 8):
                    locs.append(Loc.stack(stack + 8 * k))
                stack += next_multiple_of(a.size, 8)
        args.append(locs^)
    return Placement(args^, next_multiple_of(stack, align), align)


def layout(classes: List[Class]) -> Layout:
    """The layout of arguments of the classes `classes`, in order."""
    var shapes = List[Shape](capacity=len(classes))
    for c in classes:
        shapes.append(Shape.scalar(c))
    var p = place(shapes)
    var args = List[List[Loc]](capacity=len(classes))
    for locs in p.args:
        var each = List[Loc](capacity=len(locs))
        for l in locs:
            each.append(l.value().copy())
        args.append(each^)
    return Layout(args^, p.stack)
