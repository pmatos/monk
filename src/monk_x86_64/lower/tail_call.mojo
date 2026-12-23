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
A caller with an `sret` result does both with `tail`, which keeps the
chain's slot for the final callee's `ret`.
A build that observes memory retires the caller's stack objects, as a
return does, before the arguments are placed.

A callee's `byval` aggregates pass as a call passes them (`abi.forward`
builds the stack arguments below `%rsp` before it moves them up, since a
source may be the caller's own copy in that area). A callee with an
`sret` result returns into the memory of the call that began the chain
(the human's ruling of 2026-12-09 on #260, option (b)), so its result
must come back as the caller's does: both have no `sret` result, or both
have one of the same classes and size, and the caller forwards the
address of that memory when it comes back in memory. A tail call through
a pointer compares with each target that passes an aggregate by value
and jumps to a match by its convention.
"""

from monk_ir.dialects.core.call import matches_types
from monk_ir.ir.attr import SYM
from monk_ir.ir.body import Op
from monk_ir.text.chars import print_symbol

from monk_x86_64.abi import abi
from monk_x86_64.abi.abi import Arg, passed_shapes
from monk_x86_64.abi.layout import ByValue, place
from monk_x86_64.asm import Mem
from monk_x86_64.lower import provenance
from monk_x86_64.lower.callee import Callee
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, why
from monk_x86_64.lower.observed_stack import leave
from monk_x86_64.lower.stack import saturating_add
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
    same_return(cx, c, name)
    cx.stack.record_tail(index.value())
    reuse(
        cx,
        op,
        0,
        c.extensions.copy(),
        None,
        abi.symbol(name),
        c.byval,
    )


def same_return(cx: Cx, c: Callee, name: String) raises Unlowered:
    """Raises unless the tail callee `c`, named `name`, returns as the
    caller does: an `sret` result of the same classes and size, or none
    for both, and its aggregates can pass."""
    try:
        c.checked()
    except e:
        raise why(e)
    var mine = cx.frame.sret.copy()
    var same = Bool(mine) == Bool(c.sret)
    if same and mine:
        same = mine.value() == c.sret.value()
    if not same:
        raise Unlowered.why(
            String(
                "the tail call's callee ",
                print_symbol(name),
                " returns its sret result otherwise than the caller does",
            )
        )


def picked(mut cx: Cx, op: Op) raises Unlowered:
    """`tail_call_indirect params(...) %p, %a, %b`."""
    if len(op.operands) == 0 or len(op.attrs) != 1:
        raise Unlowered.why("tail_call_indirect takes a pointer and its params")
    var slot = cx.slot(op.operands[0])
    # The site picks a function of the module whose parameters are the
    # stated ones and whose results are the caller's: each is a target of
    # the stack figure. A pick of any other function is UB in the rule.
    var marked = List[String]()
    for name in cx.callees[]:
        var found = cx.callees[].get(name)
        var c = found.value().copy()
        if not c.index:
            continue
        if c.signature.results != cx.results:
            continue
        if not matches_types(op.attrs[0], "params", c.signature.params, 0):
            continue
        same_return(cx, c, name)
        if c.aggregates():
            marked.append(name)
        cx.stack.record_tail(c.index.value())
    # Each target that passes an aggregate by value is entered by its own
    # convention; the jump leaves the frame, so no branch rejoins.
    for name in marked:
        var c = cx.callees[].get(name).value().copy()
        var next = cx.local_label()
        cx.asm.ins("leaq", String(abi.symbol(name), "(%rip), %rax"))
        cx.asm.ins("cmpq", String(slot, ", %rax"))
        cx.asm.ins("jne", next)
        reuse(
            cx,
            op,
            1,
            List[Optional[MarkedInt]](),
            None,
            abi.symbol(name),
            c.byval,
        )
        cx.asm.label(next)
    reuse(cx, op, 1, List[Optional[MarkedInt]](), slot, "*%r11")


def reuse(
    mut cx: Cx,
    op: Op,
    first: Int,
    extensions: List[Optional[MarkedInt]],
    indirect: Optional[Mem],
    jump: String,
    byval: List[Optional[ByValue]] = List[Optional[ByValue]](),
) raises Unlowered:
    """Places `op`'s operands from `first` on as the arguments of its
    callee, forwards the caller's result-area address when its results go
    in memory, and only then loads a picked target into `%r11`; finally it
    drops the frame and jumps to `jump`. The fit check runs before any
    code is written, and the observer's calls before the arguments are
    placed, since they clobber the argument registers."""
    var args = List[Arg](capacity=len(op.operands) + 1)
    var aggregates = False
    for i in range(first, len(op.operands)):
        ref x = op.operands[i]
        var slot = cx.slot(x)
        var class_ = cx.class_(x)
        var extension: Optional[MarkedInt] = None
        if i - first < len(extensions):
            extension = extensions[i - first]
        var by: Optional[ByValue] = None
        if i - first < len(byval):
            by = byval[i - first].copy()
            aggregates = aggregates or Bool(by)
        args.append(Arg(slot, class_, extension, by))
    var outgoing = place(passed_shapes(0, args)).stack
    var hidden = Bool(cx.frame.results_address())
    if hidden:
        args.insert(0, Arg(cx.frame.results_address().value(), Class.Int))
        outgoing = place(passed_shapes(0, args)).stack
    if aggregates:
        # `abi.forward` builds the stack arguments below `%rsp` first.
        cx.stack.allocas = saturating_add(cx.stack.allocas, UInt64(outgoing))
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
    if cx.provenance and cx.frame.sret:
        # The call that began the chain owns the slot (#260's ruling (b)).
        provenance.argument_tags(cx, op.operands, first, "tail")
    elif cx.provenance:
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
