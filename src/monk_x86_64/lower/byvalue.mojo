"""Aggregates that pass by value between monk functions: `byval`
parameters and `sret` results (ADR-2026-11-09-1550, #53's stage 6;
`docs/decisions/x86-64-backend-abi.md#aggregates`).

The spec gives each its meaning by the call hooks (the human's rulings of
2026-12-05 on #53, Q1 A and Q4 A): a `byval` parameter is a fresh copy of
the caller's aggregate in the callee's frame, and an `sret` result is
copied, at the callee's `ret`, into a fresh allocation that the caller
makes before the call and that lives until the caller returns, as an
`alloca`'s does. The backend realises both with System V's convention for
C structures, so that a monk function passes them as C would:

- A `byval` argument passes by its classes (`abi.layout.place`). The
  callee's copy is the one the caller put on the stack, or, when it
  arrives in registers, 16 bytes of the callee's frame where its prologue
  stores them (`abi.receive`). A copy aligned to more than 16 bytes that
  arrives in registers moves to an allocation of its own alignment.
- The caller makes an `sret` result's memory as an `alloca` does
  (`alloca.allocate`), before it places the arguments, so one in a loop
  takes new memory on each pass. When the aggregate comes back in
  registers, the caller stores them there after the call; when it comes
  back in memory, the caller passes that memory's address first, in
  `%rdi`, and the callee copies into it at its `ret` and returns the
  address in `%rax`. The call's result is a pointer to that memory.
- At `ret`, a callee with an `sret` result reads its aggregate through
  the pointer it returns: into `%rax`, `%rdx`, `%xmm0`, `%xmm1` or
  `%st0` by its classes (`abi.returned`), or into the caller's memory.

A build that observes memory registers each copy and each slot as a stack
object of the frame that makes it, as it does an `alloca`'s. A build that
tracks pointer provenance copies the source's units and pointer
fragments into each `byval` copy at the callee's entry, names an `sret`
call's slot in the call's packet, and copies the callee's aggregate into
that slot at its `ret` (`provenance.mojo`).
"""

from monk_ir.dialects.core.types import PTR_KIND, core_type
from monk_ir.ir.attr import Type
from monk_ir.ir.module import Func

from monk_x86_64.abi.abi import passed_shapes
from monk_x86_64.abi.aggregate import Word
from monk_x86_64.abi.arg import Arg, on_stack
from monk_x86_64.abi.layout import ByValue, place
from monk_x86_64.abi.pieces import copy_bytes, load_bytes, load_xmm
from monk_x86_64.abi.pieces import word_bytes
from monk_x86_64.abi.returned import returned, store_back
from monk_x86_64.asm import Mem, Reg
from monk_x86_64.frame import Shape
from monk_x86_64.lower.alloca import allocate
from monk_x86_64.lower import provenance
from monk_x86_64.lower.callee import Callee, Layouts, callee, markers
from monk_x86_64.lower.cx import Cx, Unlowered
from monk_x86_64.lower.observed_stack import register
from monk_x86_64.width import class_of


def frame_shape(
    f: Func, layouts: Layouts, callees: Dict[String, Callee]
) raises -> Shape:
    """What the frame of `f` holds for its aggregates that pass by value,
    or raises why the backend cannot pass one of its own."""
    var own = markers(
        f.params, f.param_attrs, len(f.results), f.result_attrs, layouts
    )
    if own.problem:
        raise Error(own.problem.value())
    var shape = Shape()
    shape.sret = own.sret.copy()
    var args = incoming_args(f, own.byval)
    var p = place(passed_shapes(1 if shape.hidden() else 0, args))
    var skip = 1 if shape.hidden() else 0
    for i in range(len(args)):
        shape.areas.append(Bool(args[i].by) and not on_stack(p.args[i + skip]))
    for b in f.body.blocks:
        for op in b.ops:
            var names = List[String]()
            var name = callee(op)
            if name:
                names.append(name.value())
            elif op.name == "call_indirect":
                for n in callees:
                    names.append(n)
            for n in names:
                var c = callees.get(n)
                if not c:
                    continue
                var passes = c.value().byval.copy()
                if name:
                    try:
                        passes = c.value().at_site(op, layouts)
                    except:
                        # The call's lowering reports the marker.
                        pass
                for by in passes:
                    if by and by.value().align > 16:
                        shape.realign = True
    return shape^


def incoming_args(f: Func, byval: List[Optional[ByValue]]) -> List[Arg]:
    """The parameters of `f`, as `abi.receive` reads them, with slots to be
    filled in: each `byval` one with its aggregate."""
    var out = List[Arg](capacity=len(f.params))
    for i in range(len(f.params)):
        var by: Optional[ByValue] = None
        if i < len(byval):
            by = byval[i].copy()
        out.append(Arg(Mem(0), class_of(f.params[i].ty), None, by))
    return out^


def memory_of(ty: Type) -> UInt32:
    """The memory of a pointer type, or 0."""
    var t = core_type(ty)
    if t and t.value().kind == PTR_KIND:
        return t.value().a
    return 0


def enter(mut cx: Cx, f: Func, byval: List[Optional[ByValue]]) raises Unlowered:
    """What the prologue does for the `byval` parameters of `f` after
    `abi.receive`: a copy aligned to more than 16 bytes that arrived in
    the frame moves to an allocation of its alignment, and a build that
    observes memory registers each copy, in the order of the parameters,
    and one that tracks provenance copies each source into it."""
    for i in range(min(len(f.params), len(byval))):
        if not byval[i]:
            continue
        ref p = f.params[i]
        var b = byval[i].value().copy()
        var slot = cx.slot(p.name)
        var area: Optional[Mem] = None
        if i < len(cx.frame.byval):
            area = cx.frame.byval[i]
        if area and b.align > 16:
            allocate(cx, UInt64(b.size), UInt64(b.align), "a byval copy")
            cx.asm.ins("movq", String("%rax, ", slot))
            for k in range(min(2, (b.size + 7) // 8)):
                var from_ = Mem(area.value().disp + Int32(8 * k))
                cx.asm.ins("movq", String(from_, ", %rcx"))
                cx.asm.ins("movq", String("%rcx, ", 8 * k, "(%rax)"))
        if cx.observe_memory:
            cx.asm.ins("movq", String(slot, ", %rax"))
            register(
                cx, memory_of(p.ty), UInt64(b.size), UInt64(b.align), p.name
            )
        if cx.provenance:
            provenance.byval(cx, i, p.name, b.size)


def make_slot(
    mut cx: Cx, result: String, ty: Type, by: ByValue
) raises Unlowered:
    """Makes the memory of a call's `sret` result before the call, and
    puts its address in the result's slot. A build that tracks
    provenance names the memory in the call's open packet."""
    allocate(cx, UInt64(by.size), UInt64(by.align), "an sret result")
    cx.store(result, Reg.Rax)
    if cx.observe_memory:
        register(cx, memory_of(ty), UInt64(by.size), UInt64(by.align), result)
    if cx.provenance:
        provenance.slot(cx, result)


def take_back(mut cx: Cx, result: String, by: ByValue) raises Unlowered:
    """What a caller does after the call when an `sret` aggregate comes
    back in registers: stores them in the memory that the result's slot
    points to (`abi.returned.store_back`)."""
    store_back(cx.asm, cx.slot(result), by.classes)


def give_back(mut cx: Cx, pointer: String, by: ByValue) raises Unlowered:
    """What `ret` does in a function with an `sret` result, before the
    epilogue: reads the aggregate that `pointer` points to into the
    registers it comes back in, the SSE and x87 ones first since a piece of
    them goes through `%rax`, or copies it into the memory whose address
    the caller passed first and returns that address in `%rax`."""
    var slot = cx.slot(pointer)
    var backs = returned(by.classes)
    if not backs:
        var hidden = cx.frame.results_address()
        if not hidden:
            raise Unlowered.why("the function has no slot for its sret memory")
        cx.asm.ins("movq", String(hidden.value(), ", %rdi"))
        cx.asm.ins("movq", String(slot, ", %rsi"))
        copy_bytes(cx.asm, UInt64(by.size))
        cx.asm.ins("movq", String(hidden.value(), ", %rax"))
        return
    cx.asm.ins("movq", String(slot, ", %r11"))
    var base = Reg.R11.q()
    var words = by.classes.words.copy()
    for k in range(len(backs.value())):
        var n = word_bytes(by.size, k)
        match backs.value()[k]:
            case .xmm(x):
                load_xmm(cx.asm, base, 8 * k, n, words[k], x)
            case .st0():
                if words[k] == Word.X87:
                    cx.asm.ins("fldt", String(8 * k, "(%r11)"))
            case _:
                pass
    for k in range(len(backs.value())):
        if case .reg(r) = backs.value()[k]:
            load_bytes(cx.asm, base, 8 * k, word_bytes(by.size, k), r)
