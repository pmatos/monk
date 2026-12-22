"""Where System V AMD64 returns an aggregate by value, an `sret` result
(ADR-2026-11-09-1550), by its classes (`abi.aggregate`). Each INTEGER
eightbyte comes back in the next of `%rax` and `%rdx`, each SSE eightbyte
in the next of `%xmm0` and `%xmm1`, an SSEUP eightbyte in the high half of
the SSE register before it, X87 then X87UP in `%st0`, and a NO_CLASS
eightbyte nowhere. An aggregate whose classes say memory comes back in
memory that the caller provides: the caller passes its address first, in
`%rdi`, as `layout` places a first argument of one eightbyte, and the
callee returns that address in `%rax`, as for monk's result area
(`results`). gcc returns C structures the same way
(`docs/decisions/x86-64-backend-abi.md#aggregates`).
"""

from monk_x86_64.abi.aggregate import Classes, Word, fits_regs
from monk_x86_64.abi.pieces import store_xmm
from monk_x86_64.abi.results import result_regs
from monk_x86_64.asm import Asm, Mem, Reg


__union Back(Copyable, Equatable, Movable, Writable):
    """Where one eightbyte of an aggregate result comes back."""

    case reg(Reg)
    """In this general-purpose register."""
    case xmm(UInt8)
    """In the SSE register `%xmmN`: its low half, or its high half for an
    SSEUP eightbyte."""
    case st0()
    """In the x87 register `%st0`."""
    case nowhere()
    """In no register: a NO_CLASS eightbyte."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes the place, as a test's message shows it."""
        match self:
            case .reg(r):
                writer.write("Reg(", r, ")")
            case .xmm(n):
                writer.write("Xmm(", n, ")")
            case .st0():
                writer.write("St0")
            case .nowhere():
                writer.write("Nowhere")


def returned(c: Classes) -> Optional[List[Back]]:
    """Where each eightbyte of an aggregate result of the classes `c` comes
    back, the lowest first, or none when it comes back in memory that the
    caller provides."""
    if c.memory or not fits_regs(c.words, True):
        return None
    var regs = result_regs()
    var gp = 0
    var xmm: UInt8 = 0
    var backs = List[Back](capacity=len(c.words))
    for w in c.words:
        if w == Word.Integer:
            backs.append(Back.reg(regs[gp]))
            gp += 1
        elif w == Word.Sse:
            backs.append(Back.xmm(xmm))
            xmm += 1
        elif w == Word.SseUp:
            backs.append(Back.xmm(xmm - 1))
        elif w == Word.X87 or w == Word.X87Up:
            backs.append(Back.st0())
        else:
            backs.append(Back.nowhere())
    return backs^


def store_back(mut asm: Asm, at: Mem, c: Classes):
    """What a caller does after a call whose `sret` aggregate, of the
    classes `c`, comes back in registers: stores them, whole eightbytes,
    in the memory whose address the slot `at` holds, through `%r11`.
    Nothing, when it comes back in memory, which is already there."""
    var backs = returned(c)
    if not backs:
        return
    asm.ins("movq", String(at, ", %r11"))
    var base = Reg.R11.q()
    for k in range(len(backs.value())):
        match backs.value()[k]:
            case .reg(r):
                asm.ins("movq", String(r.q(), ", ", 8 * k, "(%r11)"))
            case .xmm(x):
                store_xmm(asm, x, c.words[k], base, 8 * k)
            case .st0():
                if c.words[k] == Word.X87:
                    asm.ins("fstpt", String(8 * k, "(%r11)"))
            case .nowhere():
                pass
