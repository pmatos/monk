"""Calls: `call` (`dialects/core/call.mojo` in `monk_ir`).

Width checks and result storage live here. `abi.call` owns outgoing
argument placement, symbol spelling and stack cleanup
(`docs/decisions/x86-64-backend-abi.md#one-emitter-for-monk-calls`).
Unmarked arguments pass as their slots hold them. Marked fixed arguments
are extended before the call
(`docs/decisions/x86-64-backend-abi.md#calls-between-monk-functions`).
Every value lives in its slot, so nothing needs saving around the call.
A call has any number of results, which `abi.results` lays out
(ADR-2026-10-30-1232): when they go in memory, the call passes the
address of its frame's result area first, and copies each result out of
the area after it. An `i128` passes as two eightbytes
(`docs/decisions/x86-64-backend-abi.md#arguments`), and comes back in
two: alone in `%rdx:%rax`, and among other results in the area. An `f32`
or `f64` passes and comes back in an SSE register
(`docs/decisions/x86-64-backend-abi.md#floats-in-sse-registers`).

`callee`, which the frame reads too, lives in `callee.mojo`.
"""

from monk_ir.ir.body import Op
from monk_ir.text.chars import print_symbol

from monk_x86_64.abi import abi
from monk_x86_64.abi.abi import Arg
from monk_x86_64.abi.results import Area, Layout
from monk_x86_64.asm import Mem
from monk_x86_64.lower.callee import callee
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, why
from monk_x86_64.width import Class, MarkedInt


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a call."""
    if name == "call":
        return call
    return None


def call(mut cx: Cx, op: Op) raises Unlowered:
    """`%r, %s = call @f %a, %b`."""
    var target = callee(op)
    if not target:
        raise Unlowered.why("call names its callee by one symbol")
    var name = target.value()
    var callees = cx.callees
    var resolved = callees[].get(name)
    if not resolved:
        raise Unlowered.why("call names no definition or external declaration")
    ref signature = resolved.value()
    var target_symbol = abi.symbol(name)
    if not signature.index and cx.scripted:
        try:
            target_symbol = cx.scripted.value().symbol(
                name, signature, op.operands
            )
        except e:
            raise why(e)
    elif not signature.index:
        var c = abi.c_symbol(name)
        if not c:
            raise Unlowered.why(
                String(
                    (
                        "the backend cannot name the C symbol of external"
                        " declaration "
                    ),
                    print_symbol(name),
                    ": it is not a word, or it starts with __funk",
                )
            )
        target_symbol = c.value()
    var args = List[Arg](capacity=len(op.operands) + 1)
    for i in range(len(op.operands)):
        ref x = op.operands[i]
        var slot = cx.slot(x)
        var extension: Optional[MarkedInt] = None
        if i < len(signature.extensions):
            extension = signature.extensions[i]
        args.append(Arg(slot, cx.class_(x), extension))
    var classes = List[Class](capacity=len(op.results))
    var into = List[Mem](capacity=len(op.results))
    for d in op.results:
        classes.append(cx.class_(d.name))
        into.extend(cx.eightbytes(d.name))
    var layout: Layout
    try:
        layout = Layout.of_classes(classes)
    except e:
        raise why(e)
    var area: Optional[Area] = None
    if layout.in_memory():
        area = cx.frame.result_area()
        if not area:
            raise Unlowered.why("the frame has no result area for the call")
    # The area's address is the call's first argument, of one eightbyte.
    if area:
        args.insert(0, Arg(area.value().address, Class.Int))
        layout.pass_area(cx.asm, area.value())
    var outgoing: UInt64
    try:
        outgoing = abi.call_symbol(
            cx.asm, target_symbol, args, signature.variadic
        )
        layout.receive(cx.asm, area, into)
    except e:
        raise why(e)
    if signature.index:
        cx.stack.calls.append((signature.index.value(), outgoing))
    else:
        cx.stack.foreign_stack = max(cx.stack.foreign_stack, outgoing + 8)
        cx.stack.callback_stack = max(cx.stack.callback_stack, outgoing + 8)
