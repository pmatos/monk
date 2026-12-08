"""How a monk function looks from outside (ADR-2026-10-30-1232): its symbol
in the object file, where its arguments arrive and, in `results`, where its
results go (ADR-2026-10-30-1232), by the System V AMD64 calling convention.
An `i128` passes as two eightbytes
(`docs/decisions/x86-64-backend-abi.md#arguments`), and an `f32` or `f64`
in an SSE register
(`docs/decisions/x86-64-backend-abi.md#floats-in-sse-registers`);
`layout` says where each one goes. The port of funk's `abi.rs`.
"""

from monk_ir.ir.names import is_word

from monk_x86_64.abi.layout import layout
from monk_x86_64.abi.regs import arg_regs
from monk_x86_64.asm import Asm, Mem, Reg
from monk_x86_64.width import Class, MarkedInt


struct Arg(Copyable, Equatable, ImplicitlyCopyable, Movable):
    """An argument of a monk call: the slot that holds it, relative to
    `%rbp`, and its class: a pair for an `i128`, whose high half is in the
    slot above (`Mem.high`), SSE for a float, and one INTEGER eightbyte for
    any other value."""

    var slot: Mem
    """The slot that holds the argument, or its low half."""
    var class_: Class
    """The argument's class."""

    var extension: Optional[MarkedInt]
    """The extension a caller applies to this narrow fixed parameter."""

    def __init__(
        out self,
        slot: Mem,
        class_: Class,
        extension: Optional[MarkedInt] = None,
    ):
        self.slot = slot
        self.class_ = class_
        self.extension = extension


def receive(mut asm: Asm, args: List[Arg], hidden: Optional[Mem]) raises Int:
    """Stores a function's incoming arguments in their frame slots after the
    standard prologue has established `%rbp`. `args` gives the declared
    parameters in order, each of its class. `hidden` is the slot
    for the result-area address, when results return in memory; it arrives
    first, in `%rdi`, and shifts the parameters along the shared layout.

    Every eightbyte is stored as it arrives, without extension, low half
    first for an `i128`. Stack arguments are read above the saved `%rbp`
    and return address, through `%rax`; `%rsp` does not change.
    Destination slots must be valid frame slots. An unencodable incoming
    stack offset raises the zero-based index into `args` for the caller's
    diagnostic; earlier stores remain in `asm`."""
    var skip = 1 if hidden else 0
    var arg_classes = List[Class](capacity=len(args))
    for a in args:
        arg_classes.append(a.class_)
    var incoming = layout(passed(skip, arg_classes))
    if hidden:
        asm.ins("movq", String(arg_regs()[0].q(), ", ", hidden.value()))
    for i in range(len(args)):
        ref locs = incoming.args[i + skip]
        var tos = [args[i].slot, args[i].slot.high()]
        for k in range(min(len(locs), 2)):
            var to = tos[k]
            match locs[k]:
                case .reg(r):
                    asm.ins("movq", String(r.q(), ", ", to))
                case .xmm(n):
                    asm.ins("movq", String("%xmm", n, ", ", to))
                case .stack(at):
                    var off = stack_arg_offset(UInt(at))
                    if not off:
                        raise i
                    asm.ins("movq", String(Mem(off.value()), ", %rax"))
                    asm.ins("movq", String("%rax, ", to))


def call(
    mut asm: Asm, callee: String, args: List[Arg], variadic: Bool = False
) raises -> UInt64:
    """Call a koan function by its source name."""
    return call_symbol(asm, symbol(callee), args, variadic)


def call_symbol(
    mut asm: Asm,
    target: String,
    args: List[Arg],
    variadic: Bool = False,
    indirect: Optional[Mem] = None,
) raises -> UInt64:
    """Emits a complete outgoing call to the assembly symbol `target`, or
    through the code address in the frame slot `indirect` when it is given,
    with its arguments in parameter order. `%rsp` must be 16-byte aligned.

    Arguments pass with the extensions selected by the signature, where
    `layout` puts them: the eightbytes on the stack are pushed from the
    top down, a hole of padding as a `subq`, then the registers are loaded.
    When the results go in memory, the first argument is the address of the
    result area, of one eightbyte (ADR-2026-10-30-1232). The call restores
    `%rsp` and leaves the results where `results` puts them. The returned
    byte count is its peak outgoing argument space, padding included, but
    not the return address: entry stack reservation accounts for that
    separately. For a variadic call, `%al` gives the number of SSE
    registers actually used, including the fixed parameters. A size
    error appends no assembly.

    This owns placement and accounting for both koan calls and executable
    entry code
    (`docs/decisions/x86-64-backend-abi.md#one-emitter-for-monk-calls`)."""
    var out = placed(args)
    var hole = 0
    for j in range(len(out.stack) - 1, -1, -1):
        if not out.stack[j]:
            hole += 8
            continue
        if hole > 0:
            asm.ins("subq", String("$", hole, ", %rsp"))
            hole = 0
        var arg = out.stack[j].value()
        if arg[1]:
            asm.ins("movq", String(arg[0], ", %rax"))
            arg[1].value().emit(asm, Reg.Rax)
            asm.ins("pushq", "%rax")
        else:
            asm.ins("pushq", String(arg[0]))
    var bytes = out.bytes
    var sse = out.sse
    asm.raw(out.regs)
    if variadic:
        asm.ins("movl", String("$", sse, ", %eax"))
    if indirect:
        asm.ins("movq", String(indirect.value(), ", %r11"))
        asm.ins("call", "*%r11")
    else:
        asm.ins("call", target)
    if bytes > 0:
        asm.ins("addq", String("$", bytes, ", %rsp"))
    return UInt64(bytes)


@fieldwise_init
struct Placed(Movable):
    """A call's arguments laid out for the one emitter: the register loads
    as assembly, the stack eightbytes by their offset, the SSE registers
    used, and the padded bytes of stack arguments."""

    var bytes: Int32
    """The padded stack arguments, which `subq` can encode."""
    var stack: List[Optional[Tuple[Mem, Optional[MarkedInt]]]]
    """Each stack eightbyte's slot and extension, by offset in eights."""
    var regs: String
    """The register loads, to go after the stack arguments."""
    var sse: UInt8
    """The SSE registers used, which a variadic call gives in `%al`."""


def placed(args: List[Arg]) raises -> Placed:
    """Lays out the arguments of a call where System V passes them, with
    the extensions the signature selects: the register loads, and the slot
    and extension of each stack eightbyte. A call pushes the stack
    eightbytes; a proper tail call leaves its caller's frame and writes
    them above `%rbp` instead (`forward`). A size error appends no
    assembly."""
    var classes = List[Class](capacity=len(args))
    for a in args:
        classes.append(a.class_)
    var l = layout(classes)
    var counted = outgoing_bytes(UInt(l.stack))
    if not counted:
        raise Error(
            "the call passes more arguments on the stack than 2 GiB holds"
        )
    var stack = List[Optional[Tuple[Mem, Optional[MarkedInt]]]](
        length=l.stack // 8, fill=None
    )
    var regs = Asm()
    var sse: UInt8 = 0
    for i in range(len(args)):
        ref locs = l.args[i]
        var slots = [args[i].slot, args[i].slot.high()]
        for k in range(min(len(locs), 2)):
            var slot = slots[k]
            match locs[k]:
                case .stack(at):
                    stack[at // 8] = (slot, args[i].extension)
                case .reg(r):
                    regs.ins("movq", String(slot, ", ", r.q()))
                    if args[i].extension:
                        args[i].extension.value().emit(regs, r)
                case .xmm(n):
                    regs.ins("movq", String(slot, ", %xmm", n))
                    sse = n + 1
    return Placed(counted.value(), stack^, regs^.finish(), sse)


def forward(mut asm: Asm, args: List[Arg]) raises -> UInt64:
    """Places the arguments of a proper tail call for a callee that reuses
    the caller's frame: the registers are loaded, and each stack argument
    is written into the caller's incoming stack-argument area above
    `%rbp`, where the callee's prologue reads it after the caller's frame
    is gone. Nothing is pushed, and `%rsp` does not change, so the caller
    can drop its frame and jump to the callee
    (`docs/decisions/x86-64-backend-abi.md#proper-tail-calls`). The
    returned byte count is the padded stack arguments, which the caller
    has already reserved (its own caller passed them to it). A size error
    appends no assembly."""
    var out = placed(args)
    var store = Asm()
    for j in range(len(out.stack)):
        if not out.stack[j]:
            continue
        var off = stack_arg_offset(UInt(8 * j))
        if not off:
            raise Error("the tail call passes an argument out of %rbp's reach")
        var arg = out.stack[j].value()
        store.ins("movq", String(arg[0], ", %rax"))
        if arg[1]:
            arg[1].value().emit(store, Reg.Rax)
        store.ins("movq", String("%rax, ", Mem(off.value())))
    asm.raw(store^.finish())
    asm.raw(out.regs)
    return UInt64(out.bytes)


def passed(hidden: Int, args: List[Class]) -> List[Class]:
    """The class of each argument of a call, in the order that `layout`
    places them: `hidden` arguments of one INTEGER eightbyte first, which
    is the address of the result area when the results go in memory
    (`results.Layout.hidden_arguments`, ADR-2026-10-30-1232), then each
    of `args`. The address takes `%rdi`, so an `i128` argument looks for
    its pair of registers from `%rsi` on. The callee's prologue reads its
    incoming arguments by this; `call` gets the address as its first
    `Arg`."""
    var out = List[Class](capacity=hidden + len(args))
    for _ in range(hidden):
        out.append(Class.Int)
    for c in args:
        out.append(c)
    return out^


def incoming_stack(params: List[Class], hidden: Bool) -> Int:
    """The padded bytes of stack arguments that a call to a function of
    `params` passes, its result-area address first when `hidden`. A proper
    tail call within the function compares its own arguments' bytes with
    this: the callee reads them from the area that the caller's caller
    reserved (`docs/decisions/x86-64-backend-abi.md#proper-tail-calls`)."""
    return layout(passed(1 if hidden else 0, params)).stack


def outgoing_bytes(bytes: UInt) -> Optional[Int32]:
    """The padded outgoing area of `bytes` must fit the signed immediate of
    `addq`."""
    if bytes > UInt(Int32.max):
        return None
    return Int32(bytes)


def stack_arg_offset(at: UInt) -> Optional[Int32]:
    """The offset from `%rbp`, after the standard prologue, of the
    eightbyte of an argument that the caller put `at` bytes above `%rsp`
    at the call (`Loc.stack`). The return address is at `8(%rbp)`, and the
    stack arguments start at `16(%rbp)`."""
    if at > UInt(Int32.max) - 16:
        return None
    return Int32(at) + 16


def c_symbol(name: String) -> Optional[String]:
    """The symbol of the external declaration `name`: the name itself, so
    that a declaration such as `@_exit` or `@__errno_location` names the C
    function it declares. None when the name is not a word, which GNU `as`
    and the ELF symbol table could not take as it is, or starts with
    `__funk`, which monk's runtime and `symbol` own."""
    if not is_word(name) or name.startswith("__funk"):
        return None
    return name


def symbol(name: String) -> String:
    """The symbol of the koan function `name` in the object file.

    A word that starts with a letter is its own symbol: letters, digits,
    `_` and `.`, as koan writes it unquoted. Any other name becomes
    `__funk_sym_` followed by its UTF-8 bytes in lower-case hexadecimal.
    That includes every name that starts with `_`, which C reserves for its
    implementation and which the toolchain uses: `ld` defines `_end` and
    `__bss_start` itself, and `as` treats `_GLOBAL_OFFSET_TABLE_` apart.
    So the mapping is one-to-one, no symbol it gives collides with the
    toolchain's or with the runtime's `__funk` symbols, and GNU `as` and
    the ELF symbol table take each one as it is. The prefix is funk's, so
    that monk's assembly is funk's, byte for byte."""
    if is_word(name) and not name.startswith("_"):
        return name
    return hex_symbol("__funk_sym_", name)


def hex_symbol(var prefix: String, name: String) -> String:
    """An ELF symbol with a reserved prefix followed by hex UTF-8 bytes."""
    var out = prefix^
    var digits = "0123456789abcdef"
    for b in name.as_bytes():
        out += String(digits[byte=Int(b >> 4)])
        out += String(digits[byte=Int(b & 15)])
    return out^
