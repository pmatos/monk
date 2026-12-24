"""The rules of a proper tail call beyond its callee's signature (#54,
ADR-2026-11-09-1553), as the human ruled them on 2026-12-05, and the port
of `lean/Koan/Core/TailCallRule.lean`.

* Q1 A: in a function with a tail call, no pointer derived from one of its
  own stack allocations escapes. A pointer is derived through `ptradd`, a
  `fieldaddr` and a branch argument, and it escapes as an operand of a
  call or a tail call, as the value a store writes, as the operand of
  `ptr_expose`, as an operand of `asm`, and as an operand of another
  dialect's op.
* Q2 A: System V AMD64 on x86-64 classifies the arguments. The callee's
  stack bytes, padded to 16, are at most the caller's incoming ones, with
  the hidden result-area pointer first when the results, or an `sret`
  aggregate, go in memory, and each `byval` argument counted as its
  aggregate by its classes (#53, `tail_call_places.mojo`); and
  a direct tail call's callee marks each result that the caller marks, with
  the same `sext` or `zext`, and returns an aggregate through `sret`
  exactly where the caller does, of the same layout (#53): the chain's
  first call copies the last callee's result (the human's ruling of
  2026-12-09 on #260, option (b)). An indirect tail call states only parameter
  types, so it checks their stack bytes; its pick admits only a function
  that marks the caller's marked results, and any other pick is UB (the
  human's ruling of 2026-12-09 on #248), which no validator can check.
* Q3 A is the op rule: a direct tail call names a function of the module,
  never an external declaration.

The registry calls this rule on every function, also on one that breaks
other rules, so it assumes nothing about the function: a value that it
cannot find a type for counts as 16 stack bytes, and a tail call that does
not decode is left to the op's own rule.
"""

from std.collections import Dict

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.markers import BYVAL, SRET, marked_layout
from monk_ir.dialects.core.tail_call_places import Place, classify, ty_words
from monk_ir.ir.attr import SYM, Attr, Type
from monk_ir.ir.body import BLOCK, OP, Op
from monk_ir.ir.module import Func
from monk_ir.ir.names import word_dialect
from monk_ir.ir.signature import attrs_of
from monk_ir.registry.spec import FuncContext

comptime NO_MARKER = 2
"""No extension marker; `sext` is 1 and `zext` is 0."""

comptime TAIL_CALL = "tail_call"
comptime TAIL_CALL_INDIRECT = "tail_call_indirect"
comptime PTR_ADD = "ptradd"
comptime FIELD_ADDR = "fieldaddr"
comptime ALLOCA = "alloca"
comptime ASM = "asm"
comptime CALL = "call"
comptime CALL_INDIRECT = "call_indirect"
comptime STORE = "store"
comptime PTR_EXPOSE = "ptr_expose"


def results_in_memory(rs: List[Type]) -> Bool:
    """Whether the results go in a result area: more than two eightbytes."""
    var total = 0
    for t in rs:
        total += ty_words(t)
    return total > 2


def marker(attrs: List[Attr]) -> Int:
    """The extension that a list of signature attributes asks for: 1 for
    `sext`, 0 for `zext`, and `NO_MARKER`."""
    if len(attrs) == 1:
        if attrs[0].is_word("sext"):
            return 1
        if attrs[0].is_word("zext"):
            return 0
    return NO_MARKER


def markers_ok(f: Func, callee: Optional[List[List[Attr]]]) -> Bool:
    """Whether every extension marker on the caller's results appears on
    the callee's result at the same place, and the callee returns an
    aggregate through `sret` exactly where the caller does, of the same
    layout (`calleeMarkersOk`). A callee may extend a result that the
    caller does not."""
    if not callee:
        return True
    var theirs = callee.value().copy()
    for i in range(len(f.results)):
        var mine = marker(f.result_attrs_of(i))
        if mine != NO_MARKER and marker(attrs_of(theirs, i)) != mine:
            return False
        var sret = marked_layout(f.result_attrs_of(i), SRET)
        if sret != marked_layout(attrs_of(theirs, i), SRET):
            return False
    return True


def value_types(f: Func) -> Dict[String, Type]:
    """The type of each value of the function: its first definition."""
    var types = Dict[String, Type]()
    for d in f.params:
        if d.name not in types:
            types[d.name] = d.ty.copy()
    for p in f.body.parts():
        if p.kind == BLOCK:
            for d in f.body.block_at(p.region, p.block).params:
                if d.name not in types:
                    types[d.name] = d.ty.copy()
        elif p.kind == OP:
            for d in f.body.op_at(p).results:
                if d.name not in types:
                    types[d.name] = d.ty.copy()
    return types^


def block_arguments(f: Func) -> Dict[String, List[String]]:
    """The arguments of each block, by its label."""
    var labels = Dict[String, List[String]]()
    for p in f.body.parts():
        if p.kind == BLOCK:
            var b = f.body.block_at(p.region, p.block)
            var names = List[String](capacity=len(b.params))
            for d in b.params:
                names.append(d.name)
            labels[b.label] = names^
    return labels^


def is_core(name: String) -> Bool:
    """Whether the op is the core's: its word is bare."""
    return word_dialect(name) == None


def callee_of(op: Op) -> Optional[String]:
    """The symbol a direct tail call names, when its one attribute is one."""
    if len(op.attrs) == 1 and op.attrs[0].kind() == SYM:
        return op.attrs[0].text()
    return None


def pass_one(
    context: FuncContext, p: Place, ty: Optional[Type], attrs: List[Attr]
) -> Optional[Place]:
    """`passedOf` then `Place.pass`: a `byval(@L)` argument passes the
    layout `@L` by its classes, and none when the module has no such layout
    or it cannot be classified; a value that the function does not define
    counts as 16 bytes on the stack."""
    var l = marked_layout(attrs, BYVAL)
    if l:
        var a = context.symbols.layout(l.value())
        if not a:
            return None
        var b = classify(a.value(), context.entries, False)
        if not b:
            return None
        return p.next_by_value(b.value())
    if ty:
        return p.next(ty.value())
    return p.at(p.gp, p.xmm, p.stack + 16)


def hidden_of(context: FuncContext, f: Func) -> Optional[Bool]:
    """`hiddenOf`: whether the function receives the address of its result
    area first, when its results go in memory or its `sret` aggregate comes
    back in memory; none when it cannot classify that aggregate."""
    if results_in_memory(f.results):
        return True
    if len(f.results) != 1:
        return False
    var l = marked_layout(f.result_attrs_of(0), SRET)
    if not l:
        return False
    var a = context.symbols.layout(l.value())
    if not a:
        return None
    var b = classify(a.value(), context.entries, True)
    if not b:
        return None
    return not b.value().returned()


def incoming_bytes(
    context: FuncContext, f: Func, hidden: Bool
) -> Optional[UInt128]:
    """`incomingBytes`: the bytes of the caller's incoming stack-argument
    area, each `byval` parameter as its aggregate."""
    var p = Place.of_hidden(hidden)
    for i in range(len(f.params)):
        var next = pass_one(
            context, p, Optional(f.params[i].ty.copy()), f.param_attrs_of(i)
        )
        if not next:
            return None
        p = next.value().copy()
    return p.bytes()


def outgoing_bytes(
    context: FuncContext,
    names: List[String],
    types: Dict[String, Type],
    hidden: Bool,
    attrs: List[List[Attr]],
) -> Optional[UInt128]:
    """The stack bytes of the arguments `names`, each with the attributes
    of its place in `attrs`: `passedBytes` of `directPassed`."""
    var p = Place.of_hidden(hidden)
    for i in range(len(names)):
        var next = pass_one(context, p, types.get(names[i]), attrs_of(attrs, i))
        if not next:
            return None
        p = next.value().copy()
    return p.bytes()


def escape_operands(op: Op) -> List[String]:
    """The values the op passes out of the function."""
    if not is_core(op.name):
        return op.operands.copy()
    if (
        op.name == CALL
        or op.name == CALL_INDIRECT
        or op.name == TAIL_CALL
        or op.name == TAIL_CALL_INDIRECT
        or op.name == ASM
    ):
        return op.operands.copy()
    if op.name == STORE or op.name == PTR_EXPOSE:
        var one = List[String](capacity=1)
        if len(op.operands) > 0:
            one.append(op.operands[0])
        return one^
    return List[String]()


def derived_values(f: Func) -> Dict[String, Bool]:
    """The values derived from one of the function's stack allocations."""
    var derived = Dict[String, Bool]()
    var edges = List[Tuple[String, String]]()
    var labels = block_arguments(f)
    var count = 0
    for p in f.body.parts():
        if p.kind == BLOCK:
            count += 1 + len(f.body.block_at(p.region, p.block).params)
            for o in f.body.block_at(p.region, p.block).ops:
                count += len(o.results)
                if o.name == ALLOCA and len(o.results) > 0:
                    derived[o.results[0].name] = True
                if (
                    (o.name == PTR_ADD or o.name == FIELD_ADDR)
                    and len(o.operands) > 0
                    and len(o.results) > 0
                ):
                    edges.append((o.operands[0], o.results[0].name))
                for s in o.succs:
                    var params = labels.get(s.label)
                    if params:
                        for i in range(min(len(s.args), len(params.value()))):
                            edges.append((s.args[i], params.value()[i]))
    for _ in range(count + 1):
        for e in edges:
            if e[0] in derived and e[1] not in derived:
                derived[e[1]] = True
    return derived^


def escapes(derived: Dict[String, Bool], f: Func) -> Optional[String]:
    """The first derived value that escapes, if one does."""
    for p in f.body.parts():
        if p.kind != OP:
            continue
        var o = f.body.op_at(p)
        for x in escape_operands(o):
            if x in derived:
                return String("%", x, " escapes as an operand of ", o.name)
    return None


def has_tail_call(f: Func) -> Bool:
    """Whether the function has a tail call, direct or indirect."""
    for p in f.body.parts():
        if p.kind == OP:
            var o = f.body.op_at(p)
            if o.name == TAIL_CALL or o.name == TAIL_CALL_INDIRECT:
                return True
    return False


def unfit(op: String, bytes: UInt128, incoming: UInt128, f: Func) -> Error:
    """The error of a tail call whose stack arguments do not fit."""
    return Error(
        String(
            op,
            " passes arguments of ",
            bytes,
            " stack bytes, more than the ",
            incoming,
            " bytes of @",
            f.name,
            "'s incoming stack arguments",
        )
    )


def check_tail_calls(
    context: FuncContext, f: Func, types: Dict[String, Type]
) raises:
    """Checks the stack bytes and the markers of each tail call
    (`stackFits` and `calleeMarkersOk`)."""
    var hidden = hidden_of(context, f)
    var incoming: Optional[UInt128] = None
    if hidden:
        incoming = incoming_bytes(context, f, hidden.value())
    for p in f.body.parts():
        if p.kind != OP:
            continue
        var o = f.body.op_at(p)
        var op: String
        var names = List[String]()
        var attrs = List[List[Attr]]()
        var sym: Optional[String] = None
        if o.name == TAIL_CALL:
            sym = callee_of(o)
            if not sym:
                continue
            op = String("tail_call @", sym.value())
            names = o.operands.copy()
            var theirs = context.symbols.func_param_attrs.get(sym.value())
            if theirs:
                attrs = theirs.value().copy()
        elif o.name == TAIL_CALL_INDIRECT:
            if len(o.operands) == 0:
                continue
            op = String("tail_call_indirect")
            for i in range(1, len(o.operands)):
                names.append(o.operands[i])
        else:
            continue
        if not incoming:
            raise Error(
                String(
                    op,
                    " cannot count @",
                    f.name,
                    "'s incoming stack arguments: a byval or sret layout",
                    " is missing or not one of 8-bit units of core types",
                )
            )
        var bytes = outgoing_bytes(context, names, types, hidden.value(), attrs)
        if not bytes:
            raise Error(
                String(
                    op,
                    " passes a byval argument whose layout is missing or",
                    " not one of 8-bit units of core types",
                )
            )
        if bytes.value() > incoming.value():
            raise unfit(op, bytes.value(), incoming.value(), f)
        if not sym:
            continue
        var result_attrs = context.symbols.func_result_attrs.get(sym.value())
        if result_attrs and not markers_ok(f, result_attrs.value().copy()):
            raise Error(
                String(
                    op,
                    " does not mark its results as @",
                    f.name,
                    " marks its own",
                )
            )


def check(context: FuncContext, f: Func) raises:
    """The core dialect's rule over a whole function: the tail-call rules
    that read the function's own allocations, its signature and its
    callee's."""
    if not has_tail_call(f):
        return
    var types = value_types(f)
    check_tail_calls(context, f, types)
    var derived = derived_values(f)
    var escaped = escapes(derived, f)
    if escaped:
        raise Error(
            String(
                (
                    "a function with a tail call passes a pointer derived from "
                    "its own allocation out of it: "
                ),
                escaped.value(),
                " in @",
                f.name,
            )
        )
