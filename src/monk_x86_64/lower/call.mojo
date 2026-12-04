"""Calls: `call` (`dialects/core/call.mojo` in `monk_ir`).

Width checks and result storage live here. `abi.call` owns outgoing
argument placement, symbol spelling and stack cleanup
(`docs/decisions/x86-64-backend-abi.md#one-emitter-for-funk-calls`).
Arguments and results move as their slots hold them, without extension
(`docs/decisions/x86-64-backend-abi.md#calls-between-funk-functions`).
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

from monk_ir.dialects.core.call import matches_types
from monk_ir.ir.body import Op
from monk_ir.text.chars import print_symbol

from monk_x86_64.abi import abi
from monk_x86_64.abi.abi import Arg
from monk_x86_64.abi.results import Area, Layout
from monk_x86_64.asm import Mem
from monk_x86_64.lower.callee import callee
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, why
from monk_x86_64.width import Class


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a call."""
    if name == "call" or name == "call_indirect":
        return call
    return None


def call(mut cx: Cx, op: Op) raises Unlowered:
    """`%r, %s = call @f %a, %b`, or
    `%r, %s = call_indirect params(...) results(...) %p, %a, %b`, which
    places the arguments after the pointer `%p` and calls through it."""
    var target = callee(op)
    var picked = op.name == "call_indirect"
    if not picked and not target:
        raise Unlowered.why("call names its callee by one symbol")
    var indirect: Optional[Mem] = None
    var index: Optional[Int] = None
    if picked:
        if len(op.operands) == 0:
            raise Unlowered.why("call_indirect needs a callee pointer")
        indirect = cx.slot(op.operands[0])
    else:
        var name = target.value()
        index = cx.callees[].get(name)
        if not index:
            raise Unlowered.why(
                String(
                    "the backend cannot lower a call to external declaration ",
                    print_symbol(name),
                )
            )
    var args = List[Arg](capacity=len(op.operands) + 1)
    for i in range(Int(picked), len(op.operands)):
        ref x = op.operands[i]
        var slot = cx.slot(x)
        args.append(Arg(slot, cx.class_(x)))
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
        outgoing = abi.call(cx.asm, target.or_else(String()), args, indirect)
        layout.receive(cx.asm, area, into)
    except e:
        raise why(e)
    if picked:
        # A compatible defined function can be selected at runtime. Include
        # each possible edge when reserving the entry stack.
        for i in range(len(cx.signatures[])):
            ref sig = cx.signatures[][i]
            if matches_types(
                op.attrs[0], "params", sig.params, 0
            ) and matches_types(op.attrs[1], "results", sig.results, 0):
                cx.stack.calls.append((i, outgoing))
        return
    cx.stack.calls.append((index.value(), outgoing))
