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

The caller (`abi.call`) and the callee's prologue (`lower.module.func`)
read this one layout. Stack accounting uses the caller's emitted byte count.
"""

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


def layout(classes: List[Class]) -> Layout:
    """The layout of arguments of the classes `classes`, in order."""
    var regs = arg_regs()
    var next = 0
    var xmm: UInt8 = 0
    var stack = 0
    var args = List[List[Loc]](capacity=len(classes))
    for c in classes:
        var n = c.words()
        if c == Class.Sse:
            if xmm < SSE_ARGS:
                args.append([Loc.xmm(xmm)])
                xmm += 1
            else:
                args.append([Loc.stack(stack)])
                stack += 8
            continue
        if next + n <= len(regs):
            var locs = List[Loc]()
            for k in range(next, next + n):
                locs.append(Loc.reg(regs[k]))
            args.append(locs^)
            next += n
        else:
            if n == 2:
                stack = next_multiple_of(stack, 16)
            var locs = List[Loc]()
            for k in range(n):
                locs.append(Loc.stack(stack + 8 * k))
            args.append(locs^)
            stack += 8 * n
    return Layout(args^, next_multiple_of(stack, 16))
