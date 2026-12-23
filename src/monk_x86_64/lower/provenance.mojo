"""Pointer identity in a scripted native test (issue #46).

Each pointer SSA value has an opaque companion word below the regular frame
slots. Block edges move the companion in the same parallel assignment as
the data word. Call packets use logical Koan parameter and result indices,
including across C callbacks. An indirect callee and the hidden native
result-area pointer occupy no packet entry.

The C observer owns allocation identities, exact signed offsets and pointer
fragments. The helper receives the actual machine bits after a load or store.
For a copy it snapshots the source before the runtime helper and checks the
destination afterwards, including overlapping moves. A zero token carries
no evidence; an explicit pointer without allocation provenance has its own
token. Numeric SSA values never carry a companion.

The observer's routines, each `__monk_prov_` and a name: `stack` for an
alloca, `item` for a function, global or declaration address, `add` for
`ptradd` and `fieldaddr`, `expose` and `from_int`, `load`, `store` and
`clear` for accesses, `copy_begin` and `copy_end` around a copy, and
`begin`, `arg`, `in`, `out`, `result` and `end` for a call's packet. A
tail call ends its caller's packet and begins its callee's in its place
(`tail_call.mojo`), with `tail` when the chain's call owns an `sret` slot.

An aggregate that passes by value (#53) is copied as the spec copies it.
A `byval` argument's packet entry is the caller's source pointer: the
callee registers its copy as a stack object and `byval` copies the
source's units and fragments into it. An `sret` call registers its slot
and names it with `slot`, and the callee's `ret` copies its aggregate
into the slot with `give`, which is also the call's result entry.
`scripts/harness/world_provenance.h` declares them.
"""

from monk_ir.dialects.core.types import core_type
from monk_ir.ir.body import Def, Op
from monk_x86_64.asm import Mem, Reg
from monk_x86_64.lower.cx import Cx, Unlowered
from monk_x86_64.width import PAIR


def service(mut cx: Cx, name: String, scratch: UInt64 = 0):
    """Call the opt-in observer at the normal SysV alignment."""
    cx.asm.ins("call", String("__monk_prov_", name))
    cx.stack.record_observer(scratch)


def tag(cx: Cx, name: String) raises Unlowered -> Mem:
    var word = cx.frame.tags.get(name)
    if not word:
        raise Unlowered.why(
            String("pointer %", name, " has no provenance slot")
        )
    return word.value()


def pointer_memory(cx: Cx, value: String) raises Unlowered -> UInt32:
    if not cx.scripted:
        raise Unlowered.why("provenance needs a scripted build")
    var ty = cx.scripted.value().types.get(value)
    if not ty:
        raise Unlowered.why(String("no type for pointer %", value))
    return core_type(ty.value()).value().a


def read_tag(mut cx: Cx, name: String, into: Reg) raises Unlowered:
    cx.asm.ins("movq", String(tag(cx, name), ", ", into.q()))


def capture(mut cx: Cx, name: String) raises Unlowered:
    cx.asm.ins("movq", String("%rax, ", tag(cx, name)))


def argument_tags(
    mut cx: Cx, operands: List[String], first: Int, routine: String = "begin"
) raises Unlowered:
    """Open one call packet before preparing hardware argument registers,
    by `routine`: `begin`, or `tail` for a tail hop that keeps the slot.
    The packet keeps the caller's frame, which a world stub's callback
    makes an `sret` slot in, as koan-ref makes it in the frame that the
    world answers in."""
    cx.asm.ins("movq", "%rbp, %rdi")
    service(cx, routine)
    for i in range(first, len(operands)):
        ref v = operands[i]
        if v in cx.frame.tags:
            cx.asm.ins("movl", String("$", i - first, ", %edi"))
            read_tag(cx, v, Reg.Rsi)
            service(cx, "arg")


def received(
    mut cx: Cx,
    defs: List[Def],
    routine: String,
    skip: List[Bool] = List[Bool](),
):
    """C checks the tag against each real, already spilled pointer, but
    those that `skip` marks, whose tags come from a copy of their own."""
    for i in range(len(defs)):
        if i < len(skip) and skip[i]:
            continue
        ref name = defs[i].name
        var token = cx.frame.tags.get(name)
        if token:
            cx.asm.ins("movl", String("$", i, ", %edi"))
            cx.asm.ins("movq", String(cx.frame.slot(name).value(), ", %rsi"))
            service(cx, routine)
            cx.asm.ins("movq", String("%rax, ", token.value()))


def returning(mut cx: Cx, operands: List[String]) raises Unlowered:
    """Fill the suspended caller's result entries before loading registers."""
    for i in range(len(operands)):
        ref v = operands[i]
        if v in cx.frame.tags:
            cx.asm.ins("movl", String("$", i, ", %edi"))
            read_tag(cx, v, Reg.Rsi)
            service(cx, "out")


def slot(mut cx: Cx, result: String) raises Unlowered:
    """Names the `sret` slot that `result` points to in the open packet."""
    read_tag(cx, result, Reg.Rdi)
    service(cx, "slot")


def byval(mut cx: Cx, index: Int, param: String, size: Int) raises Unlowered:
    """Copies the source of the `byval` argument at `index` into the copy
    that the parameter `param` points to, whose tag is already its own."""
    cx.asm.ins("movl", String("$", index, ", %edi"))
    read_tag(cx, param, Reg.Rsi)
    cx.load(Reg.Rdx, param)
    cx.asm.ins("movabsq", String("$", size, ", %rcx"))
    service(cx, "byval")


def give(mut cx: Cx, pointer: String, size: Int) raises Unlowered:
    """Copies the aggregate that `pointer` points to into the caller's
    `sret` slot, before the callee's frame is left."""
    read_tag(cx, pointer, Reg.Rdi)
    cx.load(Reg.Rsi, pointer)
    cx.asm.ins("movabsq", String("$", size, ", %rdx"))
    service(cx, "give")


def item(mut cx: Cx, result: String, symbol: String) raises Unlowered:
    var entry = cx.provenance.value()[].get(symbol)
    if not entry:
        raise Unlowered.why(String("no provenance ordinal for @", symbol))
    var origin = entry.value()
    cx.asm.ins("movl", String("$", pointer_memory(cx, result), ", %edi"))
    cx.asm.ins("movl", String("$", origin[0], ", %esi"))
    cx.asm.ins("movl", String("$", origin[1], ", %edx"))
    cx.load(Reg.Rcx, result)
    service(cx, "item")
    capture(cx, result)


def derive(mut cx: Cx, op: Op, fixed: UInt64, stride: UInt64) raises Unlowered:
    """Preserve the complete signed index independently of address wrapping."""
    ref result = op.results[0].name
    read_tag(cx, op.operands[0], Reg.Rdi)
    cx.load(Reg.Rsi, result)
    cx.asm.ins("subq", "$48, %rsp")
    var width: UInt32 = 0
    cx.asm.ins("xorl", "%eax, %eax")
    cx.asm.ins("xorl", "%edx, %edx")
    if len(op.operands) > 1:
        ref index = op.operands[1]
        width = cx.width(index)
        if width == PAIR:
            cx.load_pair(Reg.Rax, Reg.Rdx, index)
        else:
            cx.load(Reg.Rax, index)
    cx.asm.ins("movq", "%rax, (%rsp)")
    cx.asm.ins("movq", "%rdx, 8(%rsp)")
    cx.asm.ins("movabsq", String("$", fixed, ", %rax"))
    cx.asm.ins("movq", "%rax, 16(%rsp)")
    cx.asm.ins("movabsq", String("$", stride, ", %rax"))
    cx.asm.ins("movq", "%rax, 24(%rsp)")
    cx.asm.ins("movl", String("$", width, ", 32(%rsp)"))
    cx.asm.ins("movq", "%rsp, %rdx")
    service(cx, "add", 48)
    cx.asm.ins("addq", "$48, %rsp")
    capture(cx, result)


def tracked(name: String) -> Bool:
    """Whether a pointer that the op `name` defines gets its companion: here,
    at a call, or in `alloca`'s registration."""
    for known in [
        "load",
        "ptr_from_int",
        "globaladdr",
        "funcaddr",
        "ptradd",
        "fieldaddr",
        "select",
        "freeze",
        "poison",
        "call",
        "call_indirect",
        "alloca",
    ]:
        if name == known:
            return True
    return False


def after(mut cx: Cx, op: Op) raises Unlowered:
    """Attach the source identity to ordinary scalar moves after their result
    is in its native slot. These helper calls cannot clobber live registers."""
    for r in op.results:
        if r.name in cx.frame.tags and not tracked(op.name):
            raise Unlowered.why(
                String(
                    "provenance does not track the pointer that ",
                    op.name,
                    " defines",
                )
            )
    if op.name == "load" or op.name == "store":
        # A volatile load's companion comes from the world, through the
        # volatile observer. A volatile store moves real bytes like any other.
        var is_volatile = len(op.attrs) > 1 and op.attrs[1].is_word("volatile")
        if op.name == "load":
            ref v = op.results[0].name
            if v in cx.frame.tags and not is_volatile:
                ref p = op.operands[0]
                read_tag(cx, p, Reg.Rdi)
                cx.load(Reg.Rsi, p)
                cx.asm.ins("movl", String("$", pointer_memory(cx, v), ", %edx"))
                cx.load(Reg.Rcx, v)
                service(cx, "load")
                capture(cx, v)
        else:
            ref v = op.operands[0]
            ref p = op.operands[1]
            read_tag(cx, p, Reg.Rdi)
            cx.load(Reg.Rsi, p)
            if v in cx.frame.tags:
                read_tag(cx, v, Reg.Rdx)
                cx.load(Reg.Rcx, v)
                cx.asm.ins("movl", String("$", pointer_memory(cx, v), ", %r8d"))
                service(cx, "store")
            else:
                var width = cx.width(v)
                var bytes = 16 if width == PAIR else (Int(width) + 7) // 8
                cx.asm.ins("movl", String("$", bytes, ", %edx"))
                service(cx, "clear")
    elif op.name == "ptr_expose":
        ref v = op.operands[0]
        read_tag(cx, v, Reg.Rdi)
        cx.load(Reg.Rsi, v)
        service(cx, "expose")
    elif op.name == "ptr_from_int":
        ref v = op.results[0].name
        cx.asm.ins("movl", String("$", pointer_memory(cx, v), ", %edi"))
        cx.load(Reg.Rsi, v)
        service(cx, "from_int")
        capture(cx, v)
    elif op.name == "globaladdr" or op.name == "funcaddr":
        item(cx, op.results[0].name, op.attrs[0].text())
    elif op.name == "ptradd":
        derive(cx, op, 0, 1)
    elif op.name == "select" and op.results[0].name in cx.frame.tags:
        cx.load(Reg.Rcx, op.operands[0])
        read_tag(cx, op.operands[1], Reg.Rax)
        cx.asm.ins("testb", "$1, %cl")
        cx.asm.ins("cmovzq", String(tag(cx, op.operands[2]), ", %rax"))
        capture(cx, op.results[0].name)
    elif op.name == "freeze" and op.results[0].name in cx.frame.tags:
        read_tag(cx, op.operands[0], Reg.Rax)
        capture(cx, op.results[0].name)
    elif op.name == "poison" and op.results[0].name in cx.frame.tags:
        cx.asm.ins("movq", String("$0, ", tag(cx, op.results[0].name)))
