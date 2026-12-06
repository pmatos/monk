"""Calls: `call` and `call_indirect` (`dialects/core/call.mojo` in
`monk_ir`).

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

`call_indirect` places its arguments after the pointer operand and calls
through the code address that the pointer's slot holds. Its targets are
the definitions and external declarations that accept the site's types
(`Callee.accepts`). A caller extends the argument of a marked parameter
(`docs/decisions/x86-64-backend-abi.md#calls-between-monk-functions`), so
for each target with a marked parameter the call compares the pointer with
that target's address first and, when they agree, calls it with those
extensions; any other target takes the call with no extension, and with
`%al` set when a variadic declaration is among the targets. A monk callee
reads only the low bits, but a C callee may rely on the extension. A
declaration's address comes from its GOT entry, through a weak alias so
that a declaration that nothing links in compares unequal
(`docs/decisions/x86-64-backend-abi.md#indirect-calls-to-external-declarations`).
In a scripted build a declaration's address is its stub's
(`lower/scripted.mojo`), and the site compares only with declarations
whose address the module takes. A variadic one's canonical address has no stub
of its own types, so the site compares with it and calls the `_v` stub for
its own argument types.
The stack bound gets an edge to every definition among the targets, and
each declaration among them counts as a call into C, as a direct call to
it does, with no callback allowance when it promises `nocallback`. A
table's symbols are distinct, so the first-definition map holds every
one.

`callee`, which the frame reads too, lives in `callee.mojo`.
"""

from monk_ir.ir.body import Op
from monk_ir.text.chars import print_symbol

from monk_x86_64.abi import abi
from monk_x86_64.abi.abi import Arg
from monk_x86_64.abi.results import Area, Layout
from monk_x86_64.asm import Mem
from monk_x86_64.lower import provenance
from monk_x86_64.lower.callee import callee
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, why
from monk_x86_64.lower.scripted import stub_address
from monk_x86_64.width import Class, MarkedInt


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a call."""
    if name == "call":
        return call
    if name == "call_indirect":
        return picked_call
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
        target_symbol = declared_symbol(name)
    var outgoing = emit_call(
        cx,
        op,
        0,
        target_symbol,
        None,
        signature.extensions,
        signature.variadic,
    )
    if signature.index:
        cx.stack.calls.append((signature.index.value(), outgoing))
    else:
        cx.stack.foreign_stack = max(cx.stack.foreign_stack, outgoing + 8)
        if not signature.nocallback:
            cx.stack.callback_stack = max(cx.stack.callback_stack, outgoing + 8)


def emit_call(
    mut cx: Cx,
    op: Op,
    start: Int,
    target: String,
    indirect: Optional[Mem],
    extensions: List[Optional[MarkedInt]],
    variadic: Bool,
) raises Unlowered -> UInt64:
    """Emits the call of `op` with its operands from `start` on as the
    arguments, to the symbol `target` or through the slot `indirect`, and
    stores its results; returns the bytes of arguments it pushed."""
    if cx.provenance:
        provenance.argument_tags(cx, op.operands, start)
    var args = List[Arg](capacity=len(op.operands) + 1)
    for i in range(start, len(op.operands)):
        ref x = op.operands[i]
        var slot = cx.slot(x)
        var extension: Optional[MarkedInt] = None
        if i - start < len(extensions):
            extension = extensions[i - start]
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
        outgoing = abi.call_symbol(cx.asm, target, args, variadic, indirect)
        layout.receive(cx.asm, area, into)
    except e:
        raise why(e)
    if cx.provenance:
        provenance.received(cx, op.results, "result")
        provenance.service(cx, "end")
    return outgoing


def picked_call(mut cx: Cx, op: Op) raises Unlowered:
    """`%r, %s = call_indirect params(...) results(...) %p, %a, %b`."""
    if len(op.operands) == 0 or len(op.attrs) != 2:
        raise Unlowered.why(
            "call_indirect takes a pointer and its params and results"
        )
    var slot = cx.slot(op.operands[0])
    var callees = cx.callees
    var done = String()
    var most: UInt64 = 0
    var variadic = False
    for name in callees[]:
        var found = callees[].get(name)
        ref c = found.value()
        if not c.accepts(op):
            continue
        variadic = variadic or c.variadic
        var scripted = not c.index and Bool(cx.scripted)
        if scripted:
            # Only the module hands out a declaration's stub address.
            if name not in cx.scripted.value().taken or not (
                c.variadic or c.marked()
            ):
                continue
        # A declaration that no C symbol spells has no address to compare.
        elif not c.marked() or (not c.index and not abi.c_symbol(name)):
            continue
        if not done:
            done = cx.local_label()
        var next = cx.local_label()
        var target = String()
        var through: Optional[Mem] = slot
        if scripted:
            var stub = stub_address(name, c.variadic)
            cx.asm.ins("leaq", String(stub, "(%rip), %rax"))
            try:
                target = cx.scripted.value().symbol(name, c, op.operands, 1)
            except e:
                raise why(e)
            through = None
        elif c.index:
            cx.asm.ins("leaq", String(abi.symbol(name), "(%rip), %rax"))
        else:
            # A weak alias lets the site compare with a declaration that
            # nothing links in: its GOT entry is then 0.
            var alias = cx.local_label()
            cx.asm.directive(
                String(".weakref\t", alias, ", ", abi.c_symbol(name).value())
            )
            cx.asm.ins("movq", String(alias, "@GOTPCREL(%rip), %rax"))
        cx.asm.ins("cmpq", String(slot, ", %rax"))
        cx.asm.ins("jne", next)
        most = max(
            most,
            emit_call(cx, op, 1, target, through, c.extensions, c.variadic),
        )
        cx.asm.ins("jmp", done)
        cx.asm.label(next)
    var outgoing = max(most, emit_call(cx, op, 1, "", slot, [], variadic))
    if done:
        cx.asm.label(done)
    for name in callees[]:
        var found = callees[].get(name)
        ref c = found.value()
        if not c.accepts(op):
            continue
        if c.index:
            cx.stack.calls.append((c.index.value(), outgoing))
        else:
            cx.stack.foreign_stack = max(cx.stack.foreign_stack, outgoing + 8)
            if not c.nocallback:
                cx.stack.callback_stack = max(
                    cx.stack.callback_stack, outgoing + 8
                )


def declared_symbol(name: String) raises Unlowered -> String:
    """The C symbol of the external declaration `name`, or why the backend
    cannot name it."""
    var c = abi.c_symbol(name)
    if not c:
        raise Unlowered.why(unnamed(name))
    return c.value()


def unnamed(name: String) -> String:
    """Why the backend cannot name the C symbol of the external declaration
    `name`."""
    return String(
        "the backend cannot name the C symbol of external declaration ",
        print_symbol(name),
        ": it is not a word, or it starts with __funk",
    )
