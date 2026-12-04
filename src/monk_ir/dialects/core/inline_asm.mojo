"""A target-tagged inline assembly block (ADR-2026-11-09-1552).

The template, constraints and clobbers are opaque until target lowering.
An explicit effects() denotes a pure block. effects(all) gives an opaque
block every non-control effect, including observation. Individual effects
can be combined to express a block that reads memory without an event.
"""

from monk_ir.dialects.core.call import foreign
from monk_ir.dialects.core.types import MAX_MEMORY, parse_u32, ptr_type
from monk_ir.effects import Effects, MemSet
from monk_ir.ir.attr import INT, STR, Attr, Type
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes
from monk_ir.text.chars import quote


def memory_set(a: Attr) raises -> MemSet:
    var args = a.args()
    if len(args) == 1 and args[0].is_word("all"):
        return MemSet.all()
    var memories = List[String]()
    for m in args:
        var n = parse_u32(m.text())
        if m.kind() != INT or not n or n.value() > MAX_MEMORY:
            raise Error("asm memory effects take memory numbers or all")
        memories.append(m.text())
    return MemSet.these(memories^).sorted()


def declared(a: Attr) raises -> Effects:
    if not a.is_app("effects"):
        raise Error("asm requires an explicit effects declaration")
    var entries = a.args()
    if len(entries) == 1 and entries[0].is_word("all"):
        return Effects.all().caller_view()
    var e = Effects.pure()
    for arg in entries:
        if arg.is_app("reads"):
            e.reads = e.reads.join(memory_set(arg))
        elif arg.is_app("writes"):
            e.writes = e.writes.join(memory_set(arg))
        elif arg.is_app("allocates"):
            e.allocates = e.allocates.join(memory_set(arg))
        elif arg.is_word("may_ub"):
            e.may_ub = True
        elif arg.is_word("may_poison"):
            e.may_poison = True
        elif arg.is_word("observable"):
            e.observable = True
        else:
            raise Error(String("unknown or malformed asm effect ", arg))
    return e^


def decode(name: String, op: OpTypes) raises -> OpShape:
    if (
        len(op.attrs) != 5
        or op.attrs[0].kind() != STR
        or op.attrs[1].kind() != STR
        or op.attrs[2].kind() != STR
        or not op.attrs[3].is_app("clobbers")
    ):
        raise Error(
            "asm takes quoted target, template and constraints, clobbers and"
            " effects"
        )
    for clobber in op.attrs[3].args():
        if clobber.kind() != STR:
            raise Error("asm clobbers must be quoted strings")
    _ = declared(op.attrs[4])
    if foreign(op.operands) or foreign(op.results):
        raise Error("asm takes and defines values of core types")
    return OpShape()


def check(name: String, cx: OpContext, op: OpTypes) raises:
    if not cx.target:
        raise Error("asm requires a target declaration in its enclosing module")
    var target = op.attrs[0].text()
    if target != cx.target.value():
        raise Error(
            String(
                "asm target ",
                quote(target),
                " differs from enclosing module target ",
                quote(cx.target.value()),
            )
        )


def effects(name: String, op: OpTypes) -> Effects:
    if len(op.attrs) == 5:
        try:
            return declared(op.attrs[4])
        except:
            pass
    return Effects.all().caller_view()


def attr_types(name: String, attrs: List[Attr]) -> List[Type]:
    """The named memories must exist even when the block has no pointer
    operands. The generic layout checker looks up each one's pointer type."""
    var out = List[Type]()
    if len(attrs) == 5 and attrs[4].is_app("effects"):
        for effect in attrs[4].args():
            if (
                effect.is_app("reads")
                or effect.is_app("writes")
                or effect.is_app("allocates")
            ):
                for m in effect.args():
                    if m.kind() == INT:
                        var n = parse_u32(m.text())
                        if n and n.value() <= MAX_MEMORY:
                            out.append(ptr_type(n.value()))
    return out^


def asm_op() -> OpSpec:
    return (
        OpSpec("asm", decode, effects)
        .with_check(check)
        .with_attr_types(attr_types)
    )
