"""Calls: `call` (`lean/Koan/Core/Ops.lean`, `Op.decode` in
`lean/Koan/Core/Text.lean`, `Op.symbolRefs` and `Op.Valid` in
`lean/Koan/Core/Validation.lean`): the port of funk's `dialects/core/call.rs`.

`call`'s first attribute is its callee's symbol (H3,
ADR-2026-10-29-2012), as in `%s: i32 = call @sum %ten @6`, and it has any
number of operands and results of core types, none included
(ADR-2026-10-29-2008). A call to a variadic declaration may mark an extra
operand that passes an aggregate by value: `byval(i, @L)` after the callee
marks operand `i`, counted from zero, with the layout `@L`, as in
`call @printf byval(1, @pair) %fmt, %s @0` (#53, stage 7b;
`lean/Koan/Core/CallText.lean`). Validation admits a marker on an extra
operand of type `ptr<N>` whose layout lies in memory `N`, and markers that
name their operands in ascending order (`sitesAllowed` in
`lean/Koan/Core/SigAttrs.lean`). It decodes at any types, so a call that does not
match its callee still parses; validation rejects it. The callee may be
a function or an external declaration in the caller's symbol table.

`call_indirect` (`lean/Koan/Core/IndirectCall.lean`,
`lean/Koan/Core/IndirectCallText.lean`) calls through the pointer that is
its first operand, as in
`%r: i32 = call_indirect params(i32) results(i32) %p, %x @0`. Its two
attributes spell the types of its other operands and of its results; the
function the pointer selects when it runs must have exactly those types,
or the call is UB.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.markers import BYVAL, layout_over
from monk_ir.dialects.core.types import core_type, memory
from monk_ir.effects import Effects
from monk_ir.ir.attr import SYM, Attr, Type
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes
from monk_ir.text.chars import print_symbol


def byval_site(a: Attr) -> Bool:
    """Whether `a` is a call's marker `byval(i, @L)` with `i` not negative
    (`decodeByvalSites`)."""
    var args = a.app_args("byval")
    if not args or len(args.value()) != 2:
        return False
    ref xs = args.value()
    var i = xs[0].as_integer()
    return Bool(i) and not i.value().is_negative() and xs[1].kind() == SYM


def callee(op: OpTypes) raises -> String:
    """The callee of a tail call: its one attribute, a symbol."""
    if len(op.attrs) == 1 and op.attrs[0].kind() == SYM:
        return op.attrs[0].text()
    raise Error("call takes one attribute, its callee's symbol, such as @f")


def call_callee(op: OpTypes) raises -> String:
    """The callee of a call: its first attribute, a symbol, which only
    markers `byval(i, @L)` may follow (`decodeCall`)."""
    if len(op.attrs) >= 1 and op.attrs[0].kind() == SYM:
        var marked = True
        for i in range(1, len(op.attrs)):
            marked = marked and byval_site(op.attrs[i])
        if marked:
            return op.attrs[0].text()
    raise Error(
        "call takes its callee's symbol, such as @f, then only markers"
        " byval(i, @L)"
    )


def site_index(a: Attr) raises -> Int:
    """The operand that a marker `byval(i, @L)` names, or -1 when `i` does
    not fit in an `Int`, so that it names no operand of the call."""
    var i = a.app_args(BYVAL).value()[0].as_integer().value().copy()
    if not i.fits_signed(64):
        return -1
    return atol(i.magnitude_digits())


def site_error(
    cx: OpContext, op: OpTypes, fixed: Int
) raises -> Optional[String]:
    """What is wrong with a call's markers `byval(i, @L)` at a declaration
    with `fixed` parameters (`sitesAllowed`): each marks an extra operand,
    `fixed <= i`, of type `ptr<N>` with `@L` a layout of the table over the
    memory `N`, and the markers name their operands in ascending order. None
    when nothing is."""
    var last = -1
    for k in range(1, len(op.attrs)):
        ref a = op.attrs[k]
        var i = site_index(a)
        var layout = a.app_args(BYVAL).value()[1].text()
        if i < 0 or i >= len(op.operands):
            return String(
                "marks operand ",
                a.app_args(BYVAL).value()[0],
                ", which it does not pass",
            )
        if i <= last:
            return String(
                "marks operand ",
                i,
                (
                    " after a later or the same operand; markers name operands"
                    " in ascending order"
                ),
            )
        last = i
        if i < fixed:
            return String(
                "marks operand ",
                i,
                ", a fixed parameter, which only the declaration marks",
            )
        var m = memory(op.operands[i])
        if not m or not layout_over(cx.symbols, m.value(), layout):
            return String(
                "marks operand ",
                i,
                " byval(",
                print_symbol(layout),
                (
                    "), but the operand is not a ptr of the memory of a layout"
                    " so named"
                ),
            )
    return None


def foreign(tys: List[Type]) -> Optional[Type]:
    """The first type of `tys` that is not a core type."""
    for t in tys:
        if not core_type(t):
            return t.copy()
    return None


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%r: i32 = call @f %a, %b`."""
    var f = call_callee(op)
    if case .Some(t) = foreign(op.operands):
        raise Error(String("call passes values of core types, not ", t))
    if case .Some(t) = foreign(op.results):
        raise Error(String("call defines values of core types, not ", t))
    var shape = OpShape()
    shape.add_callee_ref(f^)
    return shape^


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """A definition takes precedence, and a call to it carries no marker.
    With no definition, the fixed operands
    and all result types must match an external declaration in this table."""
    var f = call_callee(op)
    var passes = type_list(op.operands)
    var defines = type_list(op.results)
    var sym = print_symbol(f)
    if case .Some(t) = cx.symbols.func_type(f):
        if len(op.attrs) > 1:
            raise Error(
                String(
                    "call ",
                    sym,
                    " marks an operand byval, but ",
                    sym,
                    " is a function, whose signature carries its markers",
                )
            )
        if t.params == op.operands and t.results == op.results:
            return
        raise Error(
            String(
                "call ",
                sym,
                " passes ",
                passes,
                " and defines ",
                defines,
                ", but ",
                sym,
                " takes ",
                type_list(t.params),
                " and returns ",
                type_list(t.results),
            )
        )
    if f in cx.symbols.externs:
        var wrong = Optional[String]()
        for declaration in cx.symbols.externs[f]:
            if declaration.accepts(op.operands, op.results):
                var e = site_error(cx, op, len(declaration.params))
                if not e:
                    return
                wrong = e
        if wrong:
            raise Error(String("call ", sym, " ", wrong.value()))
        raise Error(
            String(
                "call ",
                sym,
                " passes ",
                passes,
                " and defines ",
                defines,
                ", but no declaration of ",
                sym,
                " accepts these types",
            )
        )
    raise Error(
        String(
            "call ",
            sym,
            " passes ",
            passes,
            " and defines ",
            defines,
            ", but no function is named ",
            sym,
        )
    )


def effects(name: String, op: OpTypes) -> Effects:
    """Empty: `call`'s own rule only runs its callee. A call has its
    callee's effects too, which `Summaries` adds (`Core.Op.effects`,
    `SymbolTable.opEffects`)."""
    return Effects.pure()


def call_target(name: String, op: OpTypes) -> Optional[String]:
    """`tail_call @f` calls `@f`, as `Core.Op.callTarget?` says."""
    try:
        return callee(op)
    except:
        return None


def call_site_target(name: String, op: OpTypes) -> Optional[String]:
    """`call @f` calls `@f`, its markers or none, as `Core.Op.callTarget?`
    says."""
    try:
        return call_callee(op)
    except:
        return None


def call() -> OpSpec:
    """`call`: it calls its callee, and has its callee's effects."""
    return (
        OpSpec("call", decode, effects)
        .with_check(check)
        .with_callee(call_site_target)
    )


def matches_types(
    attribute: Attr,
    head: String,
    types: List[Type],
    start: Int,
    variadic: Bool = False,
) -> Bool:
    """Whether `attribute` is `head(...)` spelling the core types of
    `types` from index `start` on, in order. With `variadic`, it may spell
    more types after them, as the arguments of a variadic declaration."""
    var count = attribute.arg_count()
    if (
        not attribute.is_app(head)
        or count < len(types) - start
        or (not variadic and count != len(types) - start)
    ):
        return False
    for i in range(start, len(types)):
        ref ty = types[i]
        if not core_type(ty):
            return False
        var item = attribute.arg(i - start)
        if ty.args:
            if not item.is_app(ty.name) or item.args() != ty.args.value():
                return False
        elif not item.is_word(ty.name):
            return False
    return True


def decode_indirect(name: String, op: OpTypes) raises -> OpShape:
    """The first operand supplies the callee and the attributes spell its signature.
    """
    if len(op.operands) == 0 or op.operands[0] != Type.word("ptr"):
        raise Error("call_indirect requires a callee pointer of memory zero")
    if (
        len(op.attrs) != 2
        or not matches_types(op.attrs[0], "params", op.operands, 1)
        or not matches_types(op.attrs[1], "results", op.results, 0)
    ):
        raise Error(
            "call_indirect signature must match its operands and results"
        )
    var shape = OpShape()
    shape.picks_callee = True
    return shape^


def indirect_effects(name: String, op: OpTypes) -> Effects:
    """A missing or incompatible function gives immediate UB in the pick rule.
    """
    var effects = Effects.pure()
    effects.may_ub = True
    return effects^


def indirect() -> OpSpec:
    return OpSpec("call_indirect", decode_indirect, indirect_effects)
