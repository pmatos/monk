"""Control flow: `br`, `cond_br`, `ret` and `unreachable`
(`dialects/core/control.mojo` in `monk_ir`).

A branch copies the values its successor passes into the slots of that
block's arguments, as one parallel move
(`docs/decisions/x86-64-backend-lowering.md#block-arguments`), then
jumps to the block's label, unless the block comes next
(`docs/decisions/x86-64-backend-lowering.md#branches`). `cond_br` tests
bit 0 of its condition, and nothing above it
(`docs/decisions/x86-64-backend.md#values-and-widths`), before either
successor's moves. Native code holds no poison (ADR-2026-10-30-2248): a
branch on poison is UB in the source, and here it goes one way or the
other.

`ret` puts its values where the result convention says, then returns
(ADR-2026-10-30-1232): one or two eightbytes in `%rax` and `%rdx`, and
more in the caller's result area, whose address it returns in `%rax`.
An unmarked `i1` result is returned as 0 or 1 in all of its eightbyte. That is
more than C gives for a `_Bool` result, which defines only bits 0 to 7,
so code that calls C may rely only on `%al` (ADR-2026-10-30-1232).

An `i128` passes to a block argument as two copies of the parallel move,
one per half
(`docs/decisions/x86-64-backend-lowering.md#lowering-i128`). It returns
as two eightbytes: alone in `%rdx:%rax`, and among other results in the
area (`docs/decisions/x86-64-backend-abi.md#results`,
ADR-2026-10-30-1232).

`unreachable` is `ud2`. A run that reaches it is UB in the source, so
any code would do; `ud2` traps, so such a run stops at once instead of
running into whatever code comes next.
"""

from monk_ir.ir.body import Op, Succ

from monk_x86_64.abi.results import Layout
from monk_x86_64.asm import Mem, Reg
from monk_x86_64.frame import epilogue
from monk_x86_64.lower import provenance
from monk_x86_64.lower.byvalue import give_back
from monk_x86_64.lower.observed_stack import leave
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, why
from monk_x86_64.lower.moves import Step, sequence
from monk_x86_64.width import PAIR, Class


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is control flow."""
    if name == "br":
        return br
    if name == "cond_br":
        return cond_br
    if name == "ret":
        return ret
    if name == "unreachable":
        return unreachable
    return None


def br(mut cx: Cx, op: Op) raises Unlowered:
    """`br ^b(%x, %y)`."""
    if len(op.succs) != 1:
        raise Unlowered.why("br has one successor")
    var steps = moves(cx, op.succs[0])
    edge(cx, op.succs[0], steps, True)


def cond_br(mut cx: Cx, op: Op) raises Unlowered:
    """`cond_br %c, ^t(%x), ^e(%y)`. After the test, a conditional jump
    goes to one edge, the first, and the other edge's code follows it. An
    edge with nothing to move needs no code of its own, so the jump goes
    straight to its block. Otherwise the first edge's code goes after the
    other's, at a local label. Only the code that ends the branch may fall
    through into the next block, so the edges are ordered to let the one
    whose block comes next end it."""
    if len(op.operands) != 1 or len(op.succs) != 2:
        raise Unlowered.why("cond_br has one condition and two successors")
    ref c = op.operands[0]
    ref t = op.succs[0]
    ref e = op.succs[1]
    _ = cx.width(c)
    var t_steps = moves(cx, t)
    var e_steps = moves(cx, e)
    var then_first: Bool
    if len(t_steps) == 0 and len(e_steps) > 0:
        then_first = True
    elif len(t_steps) > 0 and len(e_steps) == 0:
        then_first = False
    elif len(t_steps) == 0:
        then_first = not cx.falls_through(t.label)
    else:
        then_first = cx.falls_through(t.label)
    var first = t.copy() if then_first else e.copy()
    var first_steps = t_steps.copy() if then_first else e_steps.copy()
    var jump = "jnz" if then_first else "jz"
    var last = e.copy() if then_first else t.copy()
    var last_steps = e_steps.copy() if then_first else t_steps.copy()
    cx.load(Reg.Rax, c)
    cx.asm.ins("testb", String("$1, ", Reg.Rax.at(8)))
    if len(first_steps) == 0:
        var label = cx.block_label(first.label)
        cx.asm.ins(jump, label)
        edge(cx, last, last_steps, True)
    else:
        var local = cx.local_label()
        cx.asm.ins(jump, local)
        edge(cx, last, last_steps, False)
        cx.asm.label(local)
        edge(cx, first, first_steps, True)


def moves(cx: Cx, s: Succ) raises Unlowered -> List[Step[Mem]]:
    """The steps that copy what `s` passes into the slots of its block's
    arguments."""
    var params = cx.block_params(s.label)
    if len(params) != len(s.args):
        raise Unlowered.why(
            String(
                "^",
                s.label,
                " takes ",
                len(params),
                " arguments, and the branch passes ",
                len(s.args),
            )
        )
    var pairs = List[Tuple[Mem, Mem]](capacity=len(params))
    for i in range(len(params)):
        ref p = params[i]
        ref a = s.args[i]
        var w = cx.width(p.name)
        _ = cx.width(a)
        var to = cx.slot(p.name)
        var from_ = cx.slot(a)
        pairs.append((to, from_))
        if cx.provenance and p.name in cx.frame.tags:
            pairs.append((provenance.tag(cx, p.name), provenance.tag(cx, a)))
        if w == PAIR:
            pairs.append((to.high(), from_.high()))
    return sequence(pairs)


def edge(mut cx: Cx, s: Succ, steps: List[Step[Mem]], ends: Bool):
    """The steps of the edge to `s`, then the jump to its block, unless the
    edge ends the branch (`ends`) and that block comes next. The moves go
    through `%rax`, and a cycle of them through `%rcx`."""
    var rax = Reg.Rax.q()
    var rcx = Reg.Rcx.q()
    for step in steps:
        match step:
            case .save(d):
                cx.asm.ins("movq", String(d, ", ", rcx))
            case .copy(c):
                match c[0]:
                    case .temp():
                        cx.asm.ins("movq", String(rcx, ", ", c[1]))
                    case .at(from_):
                        cx.asm.ins("movq", String(from_, ", ", rax))
                        cx.asm.ins("movq", String(rax, ", ", c[1]))
    if not (ends and cx.falls_through(s.label)):
        var label = cx.block_label(s.label)
        cx.asm.ins("jmp", label)


def ret(mut cx: Cx, op: Op) raises Unlowered:
    """`ret %a, %b`, with any number of values. A function with an `sret`
    result returns the aggregate that its one value points to
    (`byvalue.give_back`)."""
    if cx.frame.sret:
        if len(op.operands) != 1:
            raise Unlowered.why("ret gives an sret result one pointer")
        _ = cx.width(op.operands[0])
        if cx.provenance:
            provenance.give(cx, op.operands[0], cx.frame.sret.value().size)
        if cx.observe_memory:
            leave(cx)
        give_back(cx, op.operands[0], cx.frame.sret.value().copy())
        epilogue(cx.asm)
        return
    var classes = List[Class](capacity=len(op.operands))
    var from_ = List[Tuple[Mem, UInt32]](capacity=len(op.operands))
    for v in op.operands:
        var w = cx.width(v)
        classes.append(cx.class_(v))
        for slot in cx.eightbytes(v):
            from_.append((slot, w))
    var layout: Layout
    try:
        layout = Layout.of_classes(classes)
    except e:
        raise why(e)
    if cx.provenance:
        provenance.returning(cx, op.operands)
    if cx.observe_memory:
        leave(cx)
    var address = cx.frame.results_address()
    try:
        layout.give(cx.asm, address, from_, cx.frame.return_extensions)
    except e:
        raise why(e)
    epilogue(cx.asm)


def unreachable(mut cx: Cx, op: Op) raises Unlowered:
    """`unreachable`."""
    cx.asm.ins0("ud2")
