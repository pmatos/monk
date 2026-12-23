"""Lowering a module's functions to assembly
(`docs/decisions/x86-64-backend.md#frames-and-slots`): the driver of
funk's `lower/mod.rs`.

Each op family of the core dialect has a file of its own in `lower/`, as
in monk_ir's `dialects/core/`, and lowers its ops by name; `lowering.mojo`
lists the families. The driver below checks the width of every value
where it is defined, and reports, as a `Diagnostic` at the op or block,
each width and each op that the backend cannot lower: all of them, in one
pass.

Blocks are laid out in the order of the function's body, each at its own
label, and a branch jumps to its successor's label unless that block
comes next (`docs/decisions/x86-64-backend-lowering.md#branches`). A
branch copies the values it passes into its successor's arguments as one
parallel move (`moves.mojo`,
`docs/decisions/x86-64-backend-lowering.md#block-arguments`). A call
follows System V, with no extension of its arguments (`call.mojo`,
`docs/decisions/x86-64-backend-abi.md#calls-between-monk-functions`).
`ret` and `call` place and read any number of results as `abi.results`
lays them out (ADR-2026-10-30-1232). A `byval` parameter or an `sret` result
passes its aggregate as System V passes a C structure (`byvalue.mojo`). The module's text ends with each
runtime helper that one of its functions calls, once (`helpers.mojo`).

A pointer is a 64-bit address in one slot, of a memory whose layout
entry x86-64 realises: 8-bit units and 64-bit pointers (`realise.mojo`).
`ptradd`, `load` and `store` work on addresses (`memory.mojo`),
`fieldaddr` adds a field's offset and its elements' strides
(`field_addr.mojo`), `memcpy`, `memmove` and `memset` call funk's own
runtime routines (`memops.mojo`), and `alloca` moves `%rsp` below the
frame at run time, which the stack need counts (`alloca.mojo`,
`docs/decisions/x86-64-backend-lowering-memory.md`). The module's
globals follow its code and helpers as data, and `globaladdr` takes a
global's address relative to `%rip` (`globals.mojo`).
"""

from std.collections import Dict, Set
from std.memory import ArcPointer

from monk_ir.dialects.core.types import PTR_KIND, core_type
from monk_ir.ir.body import OP, ROOT, Part
from monk_ir.ir.globals import EXPORTED
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol
from monk_ir.text.printer import print_op
from monk_ir.verify.diagnostic import Diagnostic

from monk_x86_64.abi.abi import incoming_stack, receive, symbol
from monk_x86_64.asm import NO_EXEC_STACK, Asm
from monk_x86_64.frame import Frame, prologue
from monk_x86_64.lower import globals, helpers, provenance
from monk_x86_64.lower.byvalue import enter, frame_shape, incoming_args
from monk_x86_64.lower.callee import Callee, Layouts, address_taken, markers
from monk_x86_64.lower.callee import targets
from monk_x86_64.lower.cx import Cx, at, block_label
from monk_x86_64.lower.lowering import lowering
from monk_x86_64.lower.looping import looping
from monk_x86_64.lower.places import Places
from monk_x86_64.lower.realise import realised
from monk_x86_64.lower.scripted import Items, ScriptedCalls, provenance_items
from monk_x86_64.lower.stack import Function, Need, needs


@fieldwise_init
struct Lowered(Movable):
    """A module's functions, lowered."""

    var text: String
    """The assembly of every function."""
    var needs: List[Need]
    """Complete stack needs, including calls, in function order."""


@fieldwise_init
struct FuncCode(Movable):
    """One function, lowered: its code, its stack facts and the runtime
    helpers that it calls."""

    var code: String
    """The function's assembly."""
    var facts: Function
    """The stack facts of its frame and calls."""
    var used: List[Bool]
    """The runtime helpers that it calls, in `helpers` order."""


def funcs(m: Module) -> List[Func]:
    """The functions among the module's own items, in order: what funk's
    `Module::funcs` gives."""
    var out = List[Func]()
    for item in m.items:
        match item:
            case .func(f):
                out.append(f.copy())
            case _:
                pass
    return out^


def module(
    m: Module,
    scripted: Bool = False,
    observe_memory: Bool = False,
    tracked: Bool = False,
) raises List[Diagnostic] -> Lowered:
    """The assembly of every function of `m`, followed by each runtime
    helper whose routine a function calls, or raises a diagnostic for each
    part that the backend cannot lower. `m` must be valid. `tracked` makes
    a scripted test build report pointer provenance to its observer."""
    var asm = Asm()
    var out = List[Diagnostic]()
    var functions = List[Function]()
    var used = helpers.unused()
    var all = funcs(m)
    var shared = ArcPointer(targets(m, all))
    var layouts = ArcPointer(Layouts(m))
    var places = ArcPointer(Places.of(m))
    var items: Optional[Items] = None
    if tracked:
        items = provenance_items(m)
    var taken = Set[String]()
    if scripted:
        taken = address_taken(m)
    asm.directive(".text")
    for i in range(len(all)):
        var lowered = func(
            i,
            all[i],
            shared,
            layouts,
            m.layout,
            places,
            out,
            scripted,
            observe_memory or tracked,
            items,
            taken,
        )
        if lowered:
            var l = lowered.take()
            asm.raw(l.code)
            for k in range(len(used)):
                used[k] = used[k] or l.used[k]
            functions.append(l.facts.copy())
    helpers.append(asm, used)
    globals.data(m, asm, out, scripted)
    asm.raw(NO_EXEC_STACK)
    if len(out) > 0:
        raise out^
    for f in functions:
        if f.callback_stack > 0:
            var taken = address_taken(m)
            for i in range(len(all)):
                functions[i].callback_target = (
                    all[i].linkage == EXPORTED or all[i].name in taken
                )
            break
    return Lowered(asm^.finish(), needs(functions))


def func(
    i: Int,
    f: Func,
    callees: ArcPointer[Dict[String, Callee]],
    layouts: ArcPointer[Layouts],
    layout: List[MemLayout],
    places: ArcPointer[Places],
    mut out: List[Diagnostic],
    scripted: Bool = False,
    observe_memory: Bool = False,
    items: Optional[Items] = None,
    taken: Set[String] = Set[String](),
) -> Optional[FuncCode]:
    """The code of the `i`-th function, `f`, and the size of its frame, or
    `None` when it has a part that the backend cannot lower, which goes to
    `out`."""
    var entry: Optional[Int] = None
    if len(f.body.blocks) > 0:
        entry = 0
    var before = len(out)
    var frame: Frame
    var own = markers(
        f.params, f.param_attrs, len(f.results), f.result_attrs, layouts[]
    )
    try:
        frame = Frame(f, Bool(items), frame_shape(f, layouts[], callees[]))
    except e:
        out.append(at(f, entry, None, String(e)))
        return None
    var stack = Function()
    stack.frame = frame.size()
    var calls: Optional[ScriptedCalls] = None
    if scripted:
        calls = ScriptedCalls(f, taken)
    # The area above the return address that the caller of `f` made for its
    # stack arguments: a proper tail call may write its own there and no
    # further.
    var incoming_area = Int32(
        incoming_stack(
            incoming_args(f, own.byval), Bool(frame.results_address())
        )
    )
    var cx = Cx(
        i,
        frame^,
        callees,
        stack^,
        helpers.unused(),
        layout.copy(),
        places,
        looping(f),
        f.results.copy(),
        incoming_area,
        layouts,
        calls^,
        observe_memory,
        items,
    )
    for b in f.body.blocks:
        if b.label not in cx.params:
            cx.params[b.label] = b.params.copy()
    # Every width is known before any op is lowered, since a block may use a
    # value that a block after it in the list defines.
    for why in cx.define(f.params):
        out.append(at(f, entry, None, String("parameter ", why)))
    # A result type names a memory too, even when no value of it is
    # defined, as when every path ends in `unreachable`.
    for k in range(len(f.results)):
        var t = core_type(f.results[k])
        if t and t.value().kind == PTR_KIND:
            try:
                _ = realised(layout, t.value().a)
            except e:
                out.append(
                    at(f, entry, None, String("result ", k + 1, ": ", e))
                )
    for bi in range(len(f.body.blocks)):
        ref b = f.body.blocks[bi]
        for why in cx.define(b.params):
            out.append(at(f, bi, None, String("block argument ", why)))
        for n in range(len(b.ops)):
            for why in cx.define(b.ops[n].results):
                out.append(at(f, bi, n, why))
    var sym = symbol(f.name)
    cx.asm.comment(print_symbol(f.name))
    cx.asm.directive(
        String(".globl\t" if f.linkage == EXPORTED else ".local\t", sym)
    )
    cx.asm.directive(String(".type\t", sym, ", @function"))
    cx.asm.directive(".p2align\t4")
    cx.asm.label(sym)
    prologue(cx.asm, cx.frame.size())
    # The address of the function's result area, when its results go in
    # memory, arrives first, as an argument of one eightbyte, and its
    # parameters after it (ADR-2026-10-30-1232).
    var incoming = incoming_args(f, own.byval)
    for j in range(len(f.params)):
        ref d = f.params[j]
        var slot = cx.frame.slot(d.name)
        if not slot:
            out.append(
                at(
                    f,
                    entry,
                    None,
                    String("parameter %", d.name, " has no slot"),
                )
            )
            return None
        incoming[j].slot = slot.value()
    try:
        receive(cx.asm, incoming, cx.frame.results_address(), cx.frame.byval)
    except k:
        var why = String(
            "parameter %", f.params[k].name, " is out of the reach of %rbp"
        )
        out.append(at(f, entry, None, why^))
        return None
    if cx.provenance:
        var copies = List[Bool]()
        for b in own.byval:
            copies.append(Bool(b))
        provenance.received(cx, f.params, "in", copies)
    try:
        enter(cx, f, own.byval)
    except u:
        if case .why(w) = u:
            out.append(at(f, entry, None, w))
        return None
    for k in range(len(f.body.blocks)):
        cx.next = None
        if k + 1 < len(f.body.blocks):
            cx.next = f.body.blocks[k + 1].label
        cx.block = f.body.blocks[k].label
        block(i, f, cx, k, out)
    cx.asm.directive(String(".size\t", sym, ", .-", sym))
    if len(out) != before:
        return None
    return FuncCode(cx.asm.text.copy(), cx.stack.copy(), cx.helpers.copy())


def block(i: Int, f: Func, mut cx: Cx, bi: Int, mut out: List[Diagnostic]):
    """Lowers the block at `bi` of the `i`-th function, `f`, each op in
    order, and reports each op that it cannot lower."""
    ref b = f.body.blocks[bi]
    cx.asm.label(block_label(i, b.label))
    for n in range(len(b.ops)):
        ref op = b.ops[n]
        var lower = lowering(op.name)
        if not lower:
            var why: String
            var dot = op.name.find(".")
            if dot:
                why = String(
                    "the x86-64 backend lowers no op of the dialect ",
                    op.name[byte = : dot.value()],
                    ", such as ",
                    op.name,
                )
            else:
                why = String(
                    "the x86-64 backend cannot lower the op ", op.name, " yet"
                )
            out.append(at(f, bi, n, why^))
            continue
        var text = print_op(f.body, Part(OP, ROOT, bi, n), 0)
        var line = text
        var end = text.find("\n")
        if end:
            line = String(text[byte = : end.value()])
        cx.asm.comment(String(line.strip()))
        try:
            lower.value()(cx, op)
            if cx.provenance:
                provenance.after(cx, op)
        except u:
            match u:
                case .why(w):
                    out.append(at(f, bi, n, w))
                case .reported():
                    pass
            continue
        if helpers.mark(op, cx.helpers):
            cx.stack.helper_stack = helpers.helper_stack()
