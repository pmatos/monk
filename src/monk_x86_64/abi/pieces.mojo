"""How the eightbytes of an aggregate that passes by value move between
memory and the registers that carry it: a `byval` argument or an `sret`
result (ADR-2026-11-09-1550,
`docs/decisions/x86-64-backend-abi.md#aggregates`).

A read from the aggregate's own memory reads its bytes and no other: the
last eightbyte of a layout whose size is not a multiple of 8 is read in
pieces of 4, 2 and 1 bytes, from the lowest, so that a layout at the end
of a page never reads past it. A write goes to memory that the backend
made itself, a `byval` copy or an `sret` slot, rounded up to 16 bytes, so
it writes whole eightbytes. An SSE eightbyte moves through the low half of
its register, an SSEUP one through the high half of the register before it
(`movhps`), and X87 then X87UP as one `long double` (`fldt`, `fstpt`).
"""

from monk_x86_64.abi.aggregate import EIGHTBYTE, Word
from monk_x86_64.asm import Asm, Reg


def word_bytes(size: Int, k: Int) -> Int:
    """The bytes of the layout of `size` bytes that its `k`-th eightbyte
    covers: 8, or fewer for the last."""
    return min(Int(EIGHTBYTE), size - Int(EIGHTBYTE) * k)


def address(base: String, off: Int) -> String:
    """The operand `off(base)`, or `(base)` at offset 0."""
    if off == 0:
        return String("(", base, ")")
    return String(off, "(", base, ")")


def load_bytes(mut asm: Asm, base: String, off: Int, n: Int, into: Reg):
    """Loads the `n` bytes, 1 to 8, at `off(base)` into `into`, zero
    extended, reading no other byte. A size that is not a power of two
    gathers its pieces through `%r10`, so neither `base` nor `into` may be
    `%r10`."""
    if n == 8:
        asm.ins("movq", String(address(base, off), ", ", into.q()))
        return
    var done = 0
    while done < n:
        var piece = 4
        if n - done < 4:
            piece = 2 if n - done >= 2 else 1
        var to = into if done == 0 else Reg.R10
        var at = address(base, off + done)
        if piece == 4:
            asm.ins("movl", String(at, ", ", to.at(32)))
        elif piece == 2:
            asm.ins("movzwl", String(at, ", ", to.at(32)))
        else:
            asm.ins("movzbl", String(at, ", ", to.at(32)))
        if done > 0:
            asm.ins("shlq", String("$", 8 * done, ", ", Reg.R10.q()))
            asm.ins("orq", String(Reg.R10.q(), ", ", into.q()))
        done += piece


def load_xmm(
    mut asm: Asm, base: String, off: Int, n: Int, word: Word, xmm: UInt8
):
    """Loads the `n` bytes at `off(base)` into `%xmmN`: an SSEUP eightbyte
    into its high half, any other into its low half. A piece of other than
    4 or 8 bytes goes through `%rax` and `%r10`."""
    var to = String("%xmm", xmm)
    var at = address(base, off)
    if word == Word.SseUp:
        asm.ins("movhps", String(at, ", ", to))
    elif n == 8:
        asm.ins("movq", String(at, ", ", to))
    elif n == 4:
        asm.ins("movss", String(at, ", ", to))
    else:
        load_bytes(asm, base, off, n, Reg.Rax)
        asm.ins("movq", String("%rax, ", to))


def store_xmm(mut asm: Asm, xmm: UInt8, word: Word, base: String, off: Int):
    """Stores the half of `%xmmN` that holds an eightbyte of the class
    `word` at `off(base)`: the high half for SSEUP, else the low one."""
    var from_ = String("%xmm", xmm)
    if word == Word.SseUp:
        asm.ins("movhps", String(from_, ", ", address(base, off)))
    else:
        asm.ins("movq", String(from_, ", ", address(base, off)))


def copy_bytes(mut asm: Asm, size: UInt64):
    """Copies `size` bytes from `(%rsi)` to `(%rdi)`, upwards, with
    `rep movsb`, which clobbers `%rcx`, `%rsi` and `%rdi`."""
    if size == 0:
        return
    if size <= UInt64(UInt32.max):
        asm.ins("movl", String("$", size, ", %ecx"))
    else:
        asm.ins("movabsq", String("$", Int64(size), ", %rcx"))
    asm.ins0("rep movsb")
