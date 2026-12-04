"""Pointers and accesses: `ptradd`, `load` and `store`
(`dialects/core/pointer.mojo`, `load.mojo` and `store.mojo` in
`monk_ir`; `docs/decisions/x86-64-backend-lowering-memory.md`).

A pointer is a 64-bit address in one slot. The backend realises a
memory whose data layout entry has 8-bit units and 64-bit pointers, in
little-endian order, which x86-64 addresses directly: a unit is a byte,
an offset in units is an offset in bytes, and the units of a value are
its bytes in memory, least significant first. Every such memory shares
the process's address space: its allocations' addresses are one address
policy of the spec for each memory, so a pointer that `ptr_from_int`
rebuilds in a memory, from another memory's address too, may reach only
an exposed allocation of its own memory that holds the address, whose
bytes native code reaches as well (`ptr_int.mojo`). A value of a
pointer of any other memory is reported where it is defined, so no op of
that memory is lowered.

`ptradd` adds its offset, read as signed, to the address, which wraps
at 64 bits where the spec's offset does not; the two agree on every
access the spec allows (`docs/decisions/semantics-m1-memory.md#memory`).
An `i128` offset adds its low half, which is the same modulo 2^64.

`load` and `store` move the value's units, `ceil(N / 8)` bytes for an
`iN` and 8 for a pointer, with one move, or two for an `i128`. A store
of an `i1` writes its byte as 0 or 1, the zero padding the human ruled
on 2026-11-11 (pmatos/funk#231, Q2); a load of an `i1` reads its byte, whose bits
above bit 0 a value's bits above its width may be. An `f32` or `f64`
moves its 4 or 8 bytes through `%xmm0` with `movss` or `movsd`, which
copy the bits as they are, a NaN's sign and payload and a signalling
NaN included (pmatos/funk#264); a float of any other format is reported where it
is defined, as at every other float op. Their `align(A)` and
ordering need no code: x86-64 accesses any address, a misaligned access
is UB in the spec, and M1's only ordering is `nonatomic`. Nor does
`volatile` in an ordinary build: the access emits the same moves, each
once. An `i128` stays two moves, so the memory sees two accesses where
the spec records one event; koan promises no single-copy access.

`realised`, which the driver reads for every pointer value, lives in
`realise.mojo`.
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.lower.farith import format
from monk_x86_64.lower import volatile
from monk_x86_64.width import PAIR, Class, Ext, extend


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a pointer op or an access."""
    if name == "ptradd":
        return ptradd
    if name == "load":
        return load
    if name == "store":
        return store
    return None


def ptradd(mut cx: Cx, op: Op) raises Unlowered:
    """`%q: ptr<N> = ptradd %p, %k`."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why(
            "ptradd takes a pointer and an integer and defines a pointer"
        )
    ref q = op.results[0]
    _ = cx.width(q.name)
    _ = cx.width(op.operands[0])
    cx.load(Reg.Rax, op.operands[0])
    load_signed(cx, op.operands[1])
    cx.asm.ins("addq", "%rcx, %rax")
    cx.store(q.name, Reg.Rax)


def load_signed(mut cx: Cx, k: String) raises Unlowered:
    """Loads the integer `k` into `%rcx`, read as signed modulo 2^64:
    extended from its width, or the low half of an `i128`, whose slot is
    that half's. `ptradd`'s offset and `fieldaddr`'s index are read so."""
    var w = cx.width(k)
    cx.load(Reg.Rcx, k)
    if w != PAIR:
        extend(cx.asm, Ext.Sign, w, Reg.Rcx)


def moved(w: UInt32) raises Unlowered -> UInt32:
    """The bits that one move of a `w`-bit value between memory and a
    register moves: a byte for `i1`."""
    if w == 1 or w == 8:
        return 8
    if w == 16 or w == 32 or w == 64:
        return w
    raise Unlowered.why(String("an access of ", w, " bits is not one move"))


def load(mut cx: Cx, op: Op) raises Unlowered:
    """`%v: T = load nonatomic [volatile] [align(A)] %p`."""
    if len(op.operands) != 1 or len(op.results) != 1:
        raise Unlowered.why("load takes a pointer and defines one value")
    var v = op.results[0].name
    var p = op.operands[0]
    var w = cx.width(v)
    _ = cx.width(p)
    cx.load(Reg.Rcx, p)
    if cx.class_(v) == Class.Sse:
        var mov = format(cx, op, v).mov
        var slot = cx.slot(v)
        volatile.move(cx, op, v, p, False, mov, "(%rcx), %xmm0")
        cx.asm.ins("movq", String("%xmm0, ", slot))
        return
    if w == PAIR:
        volatile.move(
            cx, op, v, p, False, "movq", "(%rcx), %rax", "8(%rcx), %rdx"
        )
        cx.store_pair(v, Reg.Rax, Reg.Rdx)
        return
    var bits = moved(w)
    var mnemonic = "movq"
    if bits == 8:
        mnemonic = "movzbl"
    elif bits == 16:
        mnemonic = "movzwl"
    elif bits == 32:
        mnemonic = "movl"
    var into = "%rax" if mnemonic == "movq" else "%eax"
    volatile.move(cx, op, v, p, False, mnemonic, String("(%rcx), ", into))
    cx.store(v, Reg.Rax)


def store(mut cx: Cx, op: Op) raises Unlowered:
    """`store nonatomic [volatile] [align(A)] %v, %p`."""
    if len(op.operands) != 2 or len(op.results) != 0:
        raise Unlowered.why(
            "store takes a value and a pointer and defines nothing"
        )
    var v = op.operands[0]
    var p = op.operands[1]
    var w = cx.width(v)
    _ = cx.width(p)
    cx.load(Reg.Rcx, p)
    if cx.class_(v) == Class.Sse:
        var mov = format(cx, op, v).mov
        var slot = cx.slot(v)
        cx.asm.ins(mov, String(slot, ", %xmm0"))
        volatile.move(cx, op, v, p, True, mov, "%xmm0, (%rcx)")
        return
    if w == PAIR:
        cx.load_pair(Reg.Rax, Reg.Rdx, v)
        volatile.move(
            cx, op, v, p, True, "movq", "%rax, (%rcx)", "%rdx, 8(%rcx)"
        )
        return
    cx.load(Reg.Rax, v)
    if w == 1:
        extend(cx.asm, Ext.Zero, 1, Reg.Rax)
    var bits = moved(w)
    var mnemonic = "movq"
    if bits == 8:
        mnemonic = "movb"
    elif bits == 16:
        mnemonic = "movw"
    elif bits == 32:
        mnemonic = "movl"
    volatile.move(
        cx, op, v, p, True, mnemonic, String(Reg.Rax.at(bits), ", (%rcx)")
    )
