"""Copies, moves and sets: `memcpy`, `memmove` and `memset`
(`dialects/core/memcopy.mojo` and `memset.mojo` in `monk_ir`;
`docs/decisions/x86-64-backend-lowering-memory.md#copies-moves-and-sets`).

Each op is a call of funk's own routine of the runtime helper
`memops.s`, which the module's own object file carries, as the `i128`
division routines are carried (ADR-2026-11-09-1551). The routines are
local `__funk_rt_` symbols, so a program that only copies, moves or sets
memory links with no C library, and one that also links it never
clashes with its `memcpy`, `memmove` or `memset`.

The pointers are of a memory that the backend realises, 8-bit units and
64-bit pointers (`memory.mojo`), so a unit is a byte and a length in
units is a length in bytes. A pointer of any other memory is reported
where it is defined, so no op of it reaches here. The call passes the
destination in `%rdi`, the source, or `memset`'s `i8` value, in
`%rsi`, and the length in `%rdx`, read as unsigned: zero-extended from
its width, since a slot's bits above a value's width are unspecified. An
`i128` length whose high half is not zero saturates to `2^64 - 1`, as an
`alloca`'s count past 64 bits does: no native allocation holds 2^64
bytes, so such a length is UB, and the routine runs until it faults
rather than copy the length's low half and return. A poison length is
whatever bits the slot holds, one of the lengths that the spec chooses
from (the human's ruling of 2026-11-19 on pmatos/funk#234), and a poison `memset`
value writes whatever byte it holds, which refines poison units. The
ordering, `nonatomic` alone, needs no code.
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower import provenance
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.lower.memops_s import MEMOPS_S
from monk_x86_64.width import PAIR, Ext, extend

comptime HELPER = MEMOPS_S
"""The runtime helper: funk's own `memcpy`, `memmove` and `memset`, as
assembly, which `module.module` appends once to a module that calls
one."""

comptime HELPER_STACK: UInt64 = 8
"""The bytes of stack that a call of a routine of `HELPER` uses below
the caller's `%rsp`: its return address."""


def routine(name: String) -> Optional[String]:
    """The routine of `HELPER` that the op named `name` calls, if any."""
    if name == "memcpy":
        return String("__funk_rt_memcpy")
    if name == "memmove":
        return String("__funk_rt_memmove")
    if name == "memset":
        return String("__funk_rt_memset")
    return None


def helper(op: Op) -> Optional[String]:
    """The routine of `HELPER` that `op` calls, if it is a copy, a move
    or a set."""
    return routine(op.name)


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a copy, a move or a set."""
    if routine(name):
        return call
    return None


def call(mut cx: Cx, op: Op) raises Unlowered:
    """`memcpy nonatomic %d, %s, %n`, `memmove nonatomic %d, %s, %n` and
    `memset nonatomic %d, %v, %n`: a call of the op's routine."""
    if len(op.operands) != 3 or len(op.results) != 0:
        raise Unlowered.why(
            String(op.name, " takes three operands and defines nothing")
        )
    var routine = helper(op)
    if not routine:
        raise Unlowered.why("a copy, move or set calls the runtime helper")
    var d = op.operands[0]
    var s = op.operands[1]
    var n = op.operands[2]
    _ = cx.width(d)
    _ = cx.width(s)
    if cx.provenance and op.name != "memset":
        load_length(cx, n)
        cx.asm.ins("movq", "%rdx, %r8")
        provenance.read_tag(cx, d, Reg.Rdi)
        cx.load(Reg.Rsi, d)
        provenance.read_tag(cx, s, Reg.Rdx)
        cx.load(Reg.Rcx, s)
        provenance.service(cx, "copy_begin")
        cx.asm.ins("subq", "$16, %rsp")
        cx.asm.ins("movq", "%rax, (%rsp)")
    cx.load(Reg.Rdi, d)
    cx.load(Reg.Rsi, s)
    load_length(cx, n)
    cx.asm.ins("call", routine.value())
    if cx.provenance:
        if op.name == "memset":
            provenance.read_tag(cx, d, Reg.Rdi)
            cx.load(Reg.Rsi, d)
            load_length(cx, n)
            provenance.service(cx, "clear")
        else:
            cx.asm.ins("movq", "(%rsp), %rdi")
            cx.asm.ins("addq", "$16, %rsp")
            provenance.service(cx, "copy_end")
            cx.stack.foreign_stack = max(cx.stack.foreign_stack, UInt64(24))


def load_length(mut cx: Cx, n: String) raises Unlowered:
    """The machine helper and its observer receive the same unsigned length."""
    var w = cx.width(n)
    if w == PAIR:
        cx.load_pair(Reg.Rdx, Reg.Rax, n)
        cx.asm.ins("movq", "$-1, %rcx")
        cx.asm.ins("testq", "%rax, %rax")
        cx.asm.ins("cmovnzq", "%rcx, %rdx")
    else:
        cx.load(Reg.Rdx, n)
        extend(cx.asm, Ext.Zero, w, Reg.Rdx)
