"""Stack allocation: `alloca` (`dialects/core/alloca.mojo` in `monk_ir`;
`docs/decisions/x86-64-backend-lowering-memory.md#stack-allocation`).

Each run of an `alloca` makes a new allocation that lives until its call
returns, so one inside a loop has a new one on every pass. The backend
moves `%rsp` down at run time: below the frame, by the allocation's
bytes rounded up to 16, then down to its alignment, at least 16 so that
calls keep their aligned `%rsp`. It touches each page it passes, a page
at a time from where `%rsp` was, so the stack still grows in order and a
run that outgrows its stack faults on the guard page
(`docs/decisions/x86-64-backend.md#stack-probes`). The epilogue's `leave`
frees every allocation of the call. The allocation's bytes are not
cleared: they hold poison, which any bits refine.

Each `alloca` adds the most it can move `%rsp` to the function's stack
need, once; one in a block on a cycle of the function's branches, which
may run more than once per call, also makes the need unbounded, as a
recursion does (`stack.mojo`,
`docs/decisions/x86-64-backend-executable.md#the-figure`).

The allocation holds `count` values of its type in the memory of its
result: `ceil(N / 8)` bytes for an `iN`, and the bytes of `M`'s pointer
width for a `ptr<M>`. Without `align(A)` it is aligned as the spec says
(`MemLayout.intAlign` and `Ty.defaultAlign` in the Lean): the natural
alignment of those bytes, the least power of two at least as many, or,
for a pointer in its own memory, that memory's pointer alignment. A size
past 64 bits saturates: no stack holds it, so the run reports that it
cannot reserve its stack, or runs out of it.

`looping`, which the driver reads for every function, lives in
`looping.mojo`.
"""

from monk_ir.dialects.core.alloca import allocation
from monk_ir.dialects.core.types import (
    FLOAT_KIND,
    INT_KIND,
    PTR_KIND,
    core_type,
)
from monk_ir.ir.body import Op
from monk_ir.ir.layout import memory

from monk_x86_64.asm import Reg
from monk_x86_64.frame import PAGE
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, why
from monk_x86_64.lower.observed_stack import register
from monk_x86_64.lower.realise import realised
from monk_x86_64.lower.stack import saturating_add


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is `alloca`."""
    if name == "alloca":
        return alloca
    return None


comptime STACK_ALIGN: UInt64 = 16
"""The alignment that `%rsp` keeps at every call."""


def div_ceil(a: UInt32, b: UInt32) -> UInt64:
    """`a` over `b`, rounded up."""
    return (UInt64(a) + UInt64(b) - 1) // UInt64(b)


def next_power_of_two(u: UInt64) -> UInt64:
    """The least power of two that is at least `u`; 1 for 0."""
    var p: UInt64 = 1
    while p < u:
        p <<= 1
    return p


def saturating_mul(a: UInt64, b: UInt64) -> UInt64:
    """`a * b`, or the largest `UInt64` when that overflows."""
    if a != 0 and b > UInt64.max // a:
        return UInt64.max
    return a * b


def parse_u64(text: String) -> Optional[UInt64]:
    """The number that `text` spells, if it is one from 0 to
    `2^64 - 1`."""
    var b = text.as_bytes()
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


def sized(cx: Cx, op: Op, n: UInt32) raises Unlowered -> Tuple[UInt64, UInt64]:
    """The bytes and the alignment of the allocation of the `alloca`
    `op`, whose result is a pointer of memory `n`."""
    var found = allocation(op.attrs)
    if not found:
        raise Unlowered.why("alloca's attributes do not decode")
    var a = found.value().copy()
    var own_unit: UInt32
    try:
        own_unit = realised(cx.layout, n).unit
    except e:
        raise why(e)
    var bytes: UInt64
    var natural: Optional[UInt64] = None
    var t = a.element
    if t.kind == INT_KIND:
        bytes = div_ceil(t.a, 8)
    elif t.kind == PTR_KIND:
        var e = memory(cx.layout, t.a)
        if not e:
            raise Unlowered.why(String("no memory ", t.a))
        bytes = div_ceil(e.value().pointer, own_unit)
        if t.a == n:
            natural = e.value().alignment()
    else:
        bytes = div_ceil(1 + t.a + t.b, 8)
    # A count past 64 bits has no stack to fit in, as one just below has
    # none, so it saturates.
    var count: UInt64 = 1
    if a.count:
        count = parse_u64(a.count.value().text).or_else(UInt64.max)
    var align: UInt64
    if a.align:
        align = UInt64(a.align.value())
    elif natural:
        align = natural.value()
    else:
        align = next_power_of_two(bytes)
    return (saturating_mul(bytes, count), align)


def alloca(mut cx: Cx, op: Op) raises Unlowered:
    """`%p: ptr<N> = alloca stack T [count] [align(A)]`."""
    if len(op.operands) != 0 or len(op.results) != 1:
        raise Unlowered.why("alloca takes no operand and defines a pointer")
    ref p = op.results[0]
    _ = cx.width(p.name)
    var t = core_type(p.ty)
    if not t or t.value().kind != PTR_KIND:
        raise Unlowered.why("alloca defines a pointer")
    var s = sized(cx, op, t.value().a)
    allocate(cx, s[0], s[1], "alloca")
    cx.store(p.name, Reg.Rax)
    if cx.observe_memory:
        register(cx, t.value().a, s[0], s[1], p.name)


def allocate(
    mut cx: Cx, bytes: UInt64, natural: UInt64, what: String
) raises Unlowered:
    """Makes a new allocation of `bytes` aligned to `natural`, as an
    `alloca` does, and leaves its address in `%rax`: it moves `%rsp` down,
    probing each page it passes, and counts the most it moves towards the
    function's stack need. `what` names the op for the diagnostic of an
    alignment past a 32-bit mask. `byval` copies and `sret` slots
    (`lower/byvalue.mojo`) are made here too."""
    var align = max(natural, STACK_ALIGN)
    if align > UInt64(Int32.max):
        raise Unlowered.why(
            String(what, " aligns to ", align, " bytes, past a 32-bit mask")
        )
    var mask = -Int(align)
    var total = saturating_add(bytes, STACK_ALIGN - 1) & ~(STACK_ALIGN - 1)
    # One run counts towards the figure; one on a cycle may run again.
    var most = saturating_add(total, align - STACK_ALIGN)
    cx.stack.allocas = saturating_add(cx.stack.allocas, most)
    if cx.block in cx.looping:
        cx.stack.unbounded = True
    var wrapped = cx.local_label()
    var probe = cx.local_label()
    var done = cx.local_label()
    cx.asm.ins("movq", "%rsp, %rax")
    # `as` reads a 64-bit immediate as signed.
    cx.asm.ins("movabsq", String("$", Int64(total), ", %rcx"))
    cx.asm.ins("subq", "%rcx, %rax")
    # Past the bottom of the address space, aim at 0: the probes below
    # reach the guard page first.
    cx.asm.ins("jae", wrapped)
    cx.asm.ins("xorl", "%eax, %eax")
    cx.asm.label(wrapped)
    cx.asm.ins("andq", String("$", mask, ", %rax"))
    cx.asm.label(probe)
    cx.asm.ins("orq", "$0, (%rsp)")
    cx.asm.ins("leaq", String("-", PAGE, "(%rsp), %rcx"))
    cx.asm.ins("cmpq", "%rax, %rcx")
    cx.asm.ins("jb", done)
    cx.asm.ins("movq", "%rcx, %rsp")
    cx.asm.ins("jmp", probe)
    cx.asm.label(done)
    cx.asm.ins("movq", "%rax, %rsp")
    cx.asm.ins("orq", "$0, (%rsp)")
