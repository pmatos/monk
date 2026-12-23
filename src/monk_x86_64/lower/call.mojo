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

A callee with a `byval` parameter or an `sret` result passes its
aggregates as System V passes C structures (`byvalue.mojo`): the call
makes the `sret` memory first, places each `byval` aggregate by its
classes, and stores an `sret` aggregate that comes back in registers in
that memory. A call through a pointer compares with each such callee, as
with one whose arguments it extends. A C function takes and returns them
the same way, and so do a scripted build's world stubs, which find the
`sret` slot through the call's provenance packet, so such a build passes
an aggregate to the world only when it tracks provenance. A call to a
variadic declaration that marks an extra operand `byval(i, @L)` passes
it as a `byval` parameter (#53's stage 7b, `Callee.at_site`), and `%al`
counts its SSE eightbytes, as it does for an `sret` call's too.

`callee`, which the frame reads too, lives in `callee.mojo`.
"""

from monk_ir.ir.body import Op
from monk_ir.text.chars import print_symbol

from monk_x86_64.abi import abi
from monk_x86_64.abi.abi import Arg
from monk_x86_64.abi.layout import ByValue
from monk_x86_64.abi.results import Area, Layout
from monk_x86_64.abi.returned import returned
from monk_x86_64.asm import Mem
from monk_x86_64.lower import provenance
from monk_x86_64.lower.byvalue import make_slot, take_back
from monk_x86_64.lower.callee import Callee, callee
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
    by_value(cx, signature, name, len(op.attrs) > 1)
    var byval: List[Optional[ByValue]]
    try:
        byval = signature.at_site(op, cx.layouts[])
    except e:
        raise why(e)
    var target_symbol = abi.symbol(name)
    if not signature.index and cx.scripted:
        try:
            target_symbol = cx.scripted.value().symbol(
                name, signature, op.operands, 0, op.attrs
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
        byval,
        signature.sret,
    )
    cx.stack.record_call(signature, outgoing)


def by_value(
    cx: Cx, c: Callee, name: String, sites: Bool = False
) raises Unlowered:
    """Raises why a call cannot pass the aggregates of the callee `c`,
    named `name`, by value, if it cannot, with the call's marked extra
    operands if `sites`: a scripted build's world stub finds an `sret`
    slot and each `byval` source through the call's provenance packet, so
    only a build that tracks provenance has one."""
    if not c.aggregates() and not sites:
        return
    if not c.index and cx.scripted and not cx.provenance:
        raise Unlowered.why(
            String(
                "a scripted build passes an aggregate to the external",
                " declaration ",
                print_symbol(name),
                " only when it tracks pointer provenance",
            )
        )
    try:
        c.checked()
    except e:
        raise why(e)


def emit_call(
    mut cx: Cx,
    op: Op,
    start: Int,
    target: String,
    indirect: Optional[Mem],
    extensions: List[Optional[MarkedInt]],
    variadic: Bool,
    byval: List[Optional[ByValue]] = List[Optional[ByValue]](),
    sret: Optional[ByValue] = None,
) raises Unlowered -> UInt64:
    """Emits the call of `op` with its operands from `start` on as the
    arguments, to the symbol `target` or through the slot `indirect`, and
    stores its results; returns the bytes of arguments it pushed. `byval`
    and `sret` say how the callee's aggregates pass by value."""
    if cx.provenance:
        provenance.argument_tags(cx, op.operands, start)
    var args = List[Arg](capacity=len(op.operands) + 1)
    for i in range(start, len(op.operands)):
        ref x = op.operands[i]
        var slot = cx.slot(x)
        var extension: Optional[MarkedInt] = None
        if i - start < len(extensions):
            extension = extensions[i - start]
        var by: Optional[ByValue] = None
        if i - start < len(byval):
            by = byval[i - start].copy()
        args.append(Arg(slot, cx.class_(x), extension, by))
    if sret:
        return sret_call(
            cx, op, args^, target, indirect, sret.value(), variadic
        )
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
            cx.asm, target, args, variadic, indirect, cx.frame.save
        )
        layout.receive(cx.asm, area, into)
    except e:
        raise why(e)
    if cx.provenance:
        provenance.received(cx, op.results, "result")
        provenance.service(cx, "end")
    return outgoing


def sret_call(
    mut cx: Cx,
    op: Op,
    var args: List[Arg],
    target: String,
    indirect: Optional[Mem],
    by: ByValue,
    variadic: Bool = False,
) raises Unlowered -> UInt64:
    """Emits a call whose one result is `sret`: makes the result's memory,
    passes its address first when the aggregate comes back in memory, and
    otherwise stores the registers it comes back in there."""
    if len(op.results) != 1:
        raise Unlowered.why("a call with an sret result has one result")
    ref d = op.results[0]
    _ = cx.width(d.name)
    make_slot(cx, d.name, d.ty, by)
    if not returned(by.classes):
        args.insert(0, Arg(cx.slot(d.name), Class.Int))
    var outgoing: UInt64
    try:
        outgoing = abi.call_symbol(
            cx.asm, target, args, variadic, indirect, cx.frame.save
        )
    except e:
        raise why(e)
    take_back(cx, d.name, by)
    if cx.provenance:
        # The slot's tag is the result's: `give` filled the packet's entry.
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
        by_value(cx, c, name)
        var scripted = not c.index and Bool(cx.scripted)
        if scripted:
            # Only the module hands out a declaration's stub address. Its
            # stub takes the declaration's own convention: extended
            # arguments, aggregates by value, or a variadic one's extras.
            if name not in cx.scripted.value().taken or not (
                c.variadic or c.conventional()
            ):
                continue
        # A declaration that no C symbol spells has no address to compare.
        elif not c.conventional() or (not c.index and not abi.c_symbol(name)):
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
            emit_call(
                cx,
                op,
                1,
                target,
                through,
                c.extensions,
                c.variadic,
                c.byval,
                c.sret,
            ),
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
        cx.stack.record_call(c, outgoing)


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
