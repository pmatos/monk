"""A call's arguments laid out where System V AMD64 passes them, aggregates
that pass by value among them (`abi.layout.place`), and the code that puts
an aggregate's eightbytes there: the part of `abi` that a call and a
proper tail call share.

A `byval` argument (ADR-2026-11-09-1550) is given by the slot of the
pointer to the caller's aggregate. When it passes in registers, the
caller loads each eightbyte through `%r11` (`abi.pieces`). When it passes
on the stack, the call reserves its stack area at once, probing each page
it passes, stores its scalar eightbytes there and copies each aggregate
whole with `rep movsb`, before it loads any register. A call whose stack
area needs more than 16-byte alignment first saves `%rsp` in a slot of
the frame and aligns it down, probing as it goes, and restores it from
that slot after the call
(`docs/decisions/x86-64-backend-abi.md#aggregates`).
"""

from monk_x86_64.abi.layout import ByValue, Loc, Shape, place
from monk_x86_64.abi.pieces import copy_bytes, load_bytes, load_xmm
from monk_x86_64.abi.pieces import word_bytes
from monk_x86_64.asm import Asm, Mem, Reg
from monk_x86_64.width import Class, MarkedInt

comptime PROBE_PAGE: Int32 = 4096
"""The page a stack area is probed by, as `frame.PAGE`."""


struct Arg(Copyable, Equatable, Movable):
    """An argument of a monk call: the slot that holds it, relative to
    `%rbp`, and its class: a pair for an `i128`, whose high half is in the
    slot above (`Mem.high`), SSE for a float, and one INTEGER eightbyte for
    any other value. An aggregate that passes by value is given by the
    slot of its pointer and its classes in `by`."""

    var slot: Mem
    """The slot that holds the argument, or its low half."""
    var class_: Class
    """The argument's class."""

    var extension: Optional[MarkedInt]
    """The extension a caller applies to this narrow fixed parameter."""

    var by: Optional[ByValue]
    """How the aggregate that `slot` points to passes, for a `byval`
    argument."""

    def __init__(
        out self,
        slot: Mem,
        class_: Class,
        extension: Optional[MarkedInt] = None,
        by: Optional[ByValue] = None,
    ):
        self.slot = slot
        self.class_ = class_
        self.extension = extension
        self.by = by.copy()


def shapes(args: List[Arg]) -> List[Shape]:
    """What each argument is, for `place`."""
    var out = List[Shape](capacity=len(args))
    for a in args:
        if a.by:
            out.append(Shape.aggregate(a.by.value().copy()))
        else:
            out.append(Shape.scalar(a.class_))
    return out^


def on_stack(locs: List[Optional[Loc]]) -> Optional[Int]:
    """The offset of an aggregate that passes on the stack, from where its
    eightbytes go."""
    if len(locs) > 0 and locs[0]:
        if case .stack(at) = locs[0].value():
            return at
    return None


@fieldwise_init
struct Placed(Movable):
    """A call's arguments laid out for the one emitter: the register loads
    as assembly, the stack eightbytes by their offset, the aggregates
    copied onto the stack, the SSE registers used, and the padded bytes of
    stack arguments with their alignment."""

    var bytes: Int32
    """The padded stack arguments, which `subq` can encode."""
    var stack: List[Optional[Tuple[Mem, Optional[MarkedInt]]]]
    """Each scalar stack eightbyte's slot and extension, by offset in
    eights."""
    var copies: List[Tuple[Int, Mem, UInt64]]
    """Each aggregate on the stack: its offset above `%rsp` at the call,
    the slot of its pointer, and its bytes."""
    var regs: String
    """The register loads, to go after the stack arguments."""
    var sse: UInt8
    """The SSE registers used, which a variadic call gives in `%al`."""
    var align: Int
    """The alignment the stack area needs at the call: 16 or more."""


def outgoing_bytes(bytes: UInt) -> Optional[Int32]:
    """The padded outgoing area of `bytes` must fit the signed immediate of
    `addq`."""
    if bytes > UInt(Int32.max):
        return None
    return Int32(bytes)


def placed(args: List[Arg]) raises -> Placed:
    """Lays out the arguments of a call where System V passes them, with
    the extensions the signature selects: the register loads, and the slot
    and extension of each stack eightbyte. A call pushes the stack
    eightbytes, or stores them when an aggregate goes on the stack; a
    proper tail call leaves its caller's frame and writes them above
    `%rbp` instead (`abi.forward`). A size error appends no assembly."""
    var p = place(shapes(args))
    var counted = outgoing_bytes(UInt(p.stack))
    if not counted:
        raise Error(
            "the call passes more arguments on the stack than 2 GiB holds"
        )
    var stack = List[Optional[Tuple[Mem, Optional[MarkedInt]]]](
        length=p.stack // 8, fill=None
    )
    var copies = List[Tuple[Int, Mem, UInt64]]()
    var regs = Asm()
    var sse: UInt8 = 0
    for i in range(len(args)):
        ref locs = p.args[i]
        if args[i].by:
            var b = args[i].by.value().copy()
            var at = on_stack(locs)
            if at:
                copies.append((at.value(), args[i].slot, UInt64(b.size)))
                continue
            if len(locs) == 0:
                continue
            regs.ins("movq", String(args[i].slot, ", ", Reg.R11.q()))
            for k in range(len(locs)):
                if not locs[k]:
                    continue
                var n = word_bytes(b.size, k)
                match locs[k].value():
                    case .reg(r):
                        load_bytes(regs, Reg.R11.q(), 8 * k, n, r)
                    case .xmm(x):
                        var w = b.classes.words[k]
                        load_xmm(regs, Reg.R11.q(), 8 * k, n, w, x)
                        sse = max(sse, x + 1)
                    case .stack(_):
                        pass
            continue
        var slots = [args[i].slot, args[i].slot.high()]
        for k in range(min(len(locs), 2)):
            var slot = slots[k]
            match locs[k].value():
                case .stack(at):
                    stack[at // 8] = (slot, args[i].extension)
                case .reg(r):
                    regs.ins("movq", String(slot, ", ", r.q()))
                    if args[i].extension:
                        args[i].extension.value().emit(regs, r)
                case .xmm(n):
                    regs.ins("movq", String(slot, ", %xmm", n))
                    sse = n + 1
    return Placed(
        counted.value(), stack^, copies^, regs^.finish(), sse, p.align
    )


def has_aggregate(args: List[Arg]) -> Bool:
    """Whether one of `args` is an aggregate that passes by value."""
    for a in args:
        if a.by:
            return True
    return False


def probe_down(mut asm: Asm, size: Int32):
    """Moves `%rsp` down by `size` bytes. An area of a page or more is
    probed: `%rsp` moves a page at a time and touches each page, counting
    in `%r11`, and then makes room for the rest and touches its bottom, so
    the stack grows in order and every write to the area or below it is
    within a page of an access
    (`docs/decisions/x86-64-backend.md#stack-probes`)."""
    var pages: Int32 = 0
    var rest = size
    if size >= PROBE_PAGE:
        pages = size // PROBE_PAGE
        rest = size % PROBE_PAGE
    if pages > 0:
        var count = Reg.R11.at(32)
        asm.ins("movl", String("$", pages, ", ", count))
        asm.label("1")
        asm.ins("subq", String("$", PROBE_PAGE, ", %rsp"))
        asm.ins("orq", "$0, (%rsp)")
        asm.ins("decl", count)
        asm.ins("jnz", "1b")
    if rest > 0:
        asm.ins("subq", String("$", rest, ", %rsp"))
        asm.ins("orq", "$0, (%rsp)")


def realign(mut asm: Asm, align: Int, save: Optional[Mem] = None):
    """Saves `%rsp` in `save`, if given, and moves it down to a multiple of
    `align`, touching each page it passes, through `%rax` and `%rcx`."""
    if save:
        asm.ins("movq", String("%rsp, ", save.value()))
    asm.ins("movq", "%rsp, %rax")
    asm.ins("andq", String("$", -align, ", %rax"))
    asm.label("2")
    asm.ins("orq", "$0, (%rsp)")
    asm.ins("leaq", String("-", PROBE_PAGE, "(%rsp), %rcx"))
    asm.ins("cmpq", "%rax, %rcx")
    asm.ins("jb", "3f")
    asm.ins("movq", "%rcx, %rsp")
    asm.ins("jmp", "2b")
    asm.label("3")
    asm.ins("movq", "%rax, %rsp")
    asm.ins("orq", "$0, (%rsp)")


def stores(mut asm: Asm, area: Placed):
    """Fills the stack area that `%rsp` points to: each scalar eightbyte
    through `%rax`, with its extension, then each aggregate copied whole,
    which clobbers `%rcx`, `%rsi` and `%rdi`."""
    for j in range(len(area.stack)):
        if not area.stack[j]:
            continue
        var arg = area.stack[j].value()
        asm.ins("movq", String(arg[0], ", %rax"))
        if arg[1]:
            arg[1].value().emit(asm, Reg.Rax)
        asm.ins("movq", String("%rax, ", 8 * j, "(%rsp)"))
    for c in area.copies:
        if c[2] == 0:
            continue
        asm.ins("leaq", String(c[0], "(%rsp), %rdi"))
        asm.ins("movq", String(c[1], ", %rsi"))
        copy_bytes(asm, c[2])


def move_up(mut asm: Asm, bytes: Int32):
    """Copies the `bytes` of stack arguments that `%rsp` points to into
    the area above the return address, `16(%rbp)` on, an eightbyte at a
    time through `%rax`, counting in `%r10`: neither carries an argument,
    so the registers already loaded keep their values."""
    if bytes == 0:
        return
    asm.ins("movl", String("$", bytes // 8, ", %r10d"))
    asm.label("4")
    asm.ins("movq", "-8(%rsp,%r10,8), %rax")
    asm.ins("movq", "%rax, 8(%rbp,%r10,8)")
    asm.ins("decq", "%r10")
    asm.ins("jnz", "4b")
