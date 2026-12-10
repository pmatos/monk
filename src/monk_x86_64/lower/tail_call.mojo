"""Proper tail calls: `tail_call` and `tail_call_indirect` (#54,
ADR-2026-11-09-1553).

A tail call reuses the caller's frame. Its callee's arguments take the
registers where System V passes them, and its stack arguments are written
into the area above `%rbp` that the caller's own caller reserved for the
caller's arguments, which the caller has already read. Then `leave` drops
the caller's frame, and a jump enters the callee with the caller's return
address still on the stack: the callee returns to the caller's caller
(`docs/decisions/x86-64-backend-tail-calls.md`).

The callee's stack arguments must fit that area. A tail call whose
arguments need more bytes is rejected here, since reusing the frame would
write outside what the caller's caller reserved; validation rejects it
under the System V rule too. A direct tail call names a function of the
module (the human's ruling of 2026-12-05 on #54, Q3 A), so a declaration
is rejected. An indirect one jumps through its pointer, whose target the
pick rule already requires to be such a function.

When the caller's results go in memory, it forwards the address of its
own result area, which it received first, as the callee's first argument.
A picked target is loaded into `%r11`, which carries no argument, before
the frame goes. The stack figure records each tail edge as replacing the
frame (`stack.mojo`).

In a scripted build that tracks provenance, the caller's call packet is
handed to the callee: the tail call ends it and begins the callee's in
its place, with the tail call's pointer arguments, so the callee's `in`
reads them and its `out` fills the packet that the caller's caller reads.
A build that observes memory retires the caller's stack objects, as a
return does, before the arguments are placed.
"""

from monk_ir.dialects.core.call import matches_types
from monk_ir.ir.attr import SYM
from monk_ir.ir.body import Op
from monk_ir.text.chars import print_symbol

from monk_x86_64.abi import abi
from monk_x86_64.abi.abi import Arg
from monk_x86_64.abi.layout import layout
from monk_x86_64.asm import Mem
from monk_x86_64.lower import provenance
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, why
from monk_x86_64.lower.observed_stack import leave
from monk_x86_64.width import Class, MarkedInt


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a proper tail call."""
    if name == "tail_call":
        return tail_call
    if name == "tail_call_indirect":
        return picked
    return None


def direct(op: Op) -> Optional[String]:
    """The function that `tail_call` names, if `op` is one."""
    if (
        op.name == "tail_call"
        and len(op.attrs) == 1
        and op.attrs[0].kind() == SYM
    ):
        return op.attrs[0].text()
    return None


def tail_call(mut cx: Cx, op: Op) raises Unlowered:
    """`tail_call @f %a, %b`."""
    var target = direct(op)
    if not target:
        raise Unlowered.why("tail_call names its callee by one symbol")
    var name = target.value()
    var found = cx.callees[].get(name)
    if not found:
        raise Unlowered.why(
            String("tail_call names no definition: ", print_symbol(name))
        )
    var c = found.value().copy()
    var index = c.index
    if not index:
        raise Unlowered.why(
            String(
                "tail_call ",
                print_symbol(name),
                " names an external declaration: a tail call's callee is",
                " a function of the module",
            )
        )
    cx.stack.tails.append(index.value())
    reuse(
        cx,
        op,
        0,
        c.extensions.copy(),
        None,
        abi.symbol(name),
    )


def picked(mut cx: Cx, op: Op) raises Unlowered:
    """`tail_call_indirect params(...) %p, %a, %b`."""
    if len(op.operands) == 0 or len(op.attrs) != 1:
        raise Unlowered.why("tail_call_indirect takes a pointer and its params")
    var slot = cx.slot(op.operands[0])
    # The site picks a function of the module whose parameters are the
    # stated ones and whose results are the caller's: each is a target of
    # the stack figure. A pick of any other function is UB in the rule.
    for name in cx.callees[]:
        var found = cx.callees[].get(name)
        var c = found.value().copy()
        if not c.index:
            continue
        if c.signature.results != cx.results:
            continue
        if not matches_types(op.attrs[0], "params", c.signature.params, 0):
            continue
        cx.stack.tails.append(c.index.value())
    reuse(cx, op, 1, List[Optional[MarkedInt]](), slot, "*%r11")


def reuse(
    mut cx: Cx,
    op: Op,
    first: Int,
    extensions: List[Optional[MarkedInt]],
    indirect: Optional[Mem],
    jump: String,
) raises Unlowered:
    """Places `op`'s operands from `first` on as the arguments of its
    callee, forwards the caller's result-area address when its results go
    in memory, and only then loads a picked target into `%r11`; finally it
    drops the frame and jumps to `jump`. The fit check runs before any
    code is written, and the observer's calls before the arguments are
    placed, since they clobber the argument registers."""
    var args = List[Arg](capacity=len(op.operands) + 1)
    var classes = List[Class](capacity=len(op.operands))
    for i in range(first, len(op.operands)):
        ref x = op.operands[i]
        var slot = cx.slot(x)
        var class_ = cx.class_(x)
        var extension: Optional[MarkedInt] = None
        if i - first < len(extensions):
            extension = extensions[i - first]
        args.append(Arg(slot, class_, extension))
        classes.append(class_)
    var hidden = Bool(cx.frame.results_address())
    if hidden:
        args.insert(0, Arg(cx.frame.results_address().value(), Class.Int))
    var outgoing = layout(abi.passed(1 if hidden else 0, classes)).stack
    if outgoing > Int(cx.incoming):
        raise Unlowered.why(
            String(
                "the tail call passes ",
                outgoing,
                " bytes of stack arguments, and the caller's incoming",
                " area holds ",
                cx.incoming,
            )
        )
    if cx.provenance:
        provenance.service(cx, "end")
        provenance.argument_tags(cx, op.operands, first)
    if cx.observe_memory:
        leave(cx)
    try:
        _ = abi.forward(cx.asm, args)
    except e:
        raise why(e)
    if indirect:
        cx.asm.ins("movq", String(indirect.value(), ", %r11"))
    cx.asm.ins0("leave")
    cx.asm.ins("jmp", jump)
