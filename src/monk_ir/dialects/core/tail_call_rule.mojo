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
  the hidden result-area pointer first when the results go in memory; and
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
from monk_ir.dialects.core.markers import SRET, marked_layout
from monk_ir.dialects.core.types import (
    FLOAT_KIND,
    INT_KIND,
    PTR_KIND,
    core_type,
)
from monk_ir.ir.attr import SYM, Attr, Type
from monk_ir.ir.body import BLOCK, OP, Op
from monk_ir.ir.module import Func
from monk_ir.ir.names import word_dialect
from monk_ir.ir.signature import attrs_of
from monk_ir.registry.spec import FuncContext

comptime GP_ARGS = 6
"""The general-purpose registers that carry integer arguments."""

comptime SSE_ARGS = 8
"""The SSE registers that carry float arguments."""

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


def align16(n: Int) -> Int:
    """The least multiple of 16 that is at least `n`."""
    return (n + 15) // 16 * 16


def words(ty: Type) -> Int:
    """The eightbytes that a value of the type takes."""
    var t = core_type(ty)
    if not t:
        return 2
    var c = t.value()
    if c.kind == FLOAT_KIND:
        return max(1, (1 + Int(c.a) + Int(c.b) + 63) // 64)
    if c.kind == PTR_KIND:
        return 1
    return max(1, (Int(c.a) + 63) // 64)


@fieldwise_init
struct Place(Copyable, Movable):
    """The registers and stack bytes taken by the arguments placed so far."""

    var gp: Int
    """The general-purpose registers in use."""
    var xmm: Int
    """The SSE registers in use."""
    var stack: Int
    """The stack bytes taken."""

    def next(self, ty: Type) -> Place:
        """Places one argument after those placed so far, by System V
        AMD64 (`src/monk_x86_64/abi/layout.mojo`). A type that it cannot
        classify counts as 16 bytes on the stack."""
        var t = core_type(ty)
        if not t:
            return Self(self.gp, self.xmm, self.stack + 16)
        var c = t.value()
        if c.kind == PTR_KIND:
            if self.gp < GP_ARGS:
                return Self(self.gp + 1, self.xmm, self.stack)
            return Self(self.gp, self.xmm, self.stack + 8)
        if c.kind == FLOAT_KIND:
            var w = 1 + Int(c.a) + Int(c.b)
            if w <= 64:
                if self.xmm < SSE_ARGS:
                    return Self(self.gp, self.xmm + 1, self.stack)
                return Self(self.gp, self.xmm, self.stack + 8)
            if w <= 128:
                if self.xmm < SSE_ARGS:
                    return Self(self.gp, self.xmm + 1, self.stack)
                return Self(self.gp, self.xmm, align16(self.stack) + 16)
            return Self(self.gp, self.xmm, self.stack + 8 * words(ty))
        var w = Int(c.a)
        if w <= 64:
            if self.gp < GP_ARGS:
                return Self(self.gp + 1, self.xmm, self.stack)
            return Self(self.gp, self.xmm, self.stack + 8)
        if w <= 128:
            if self.gp + 2 <= GP_ARGS:
                return Self(self.gp + 2, self.xmm, self.stack)
            return Self(self.gp, self.xmm, align16(self.stack) + 16)
        return Self(self.gp, self.xmm, self.stack + 8 * words(ty))


def stack_bytes(hidden: Bool, tys: List[Type]) -> Int:
    """The stack bytes that the arguments `tys` take, padded to 16, with
    the hidden result-area pointer first when `hidden`."""
    var p = Place(1 if hidden else 0, 0, 0)
    for t in tys:
        p = p.next(t)
    return align16(p.stack)


def results_in_memory(rs: List[Type]) -> Bool:
    """Whether the results go in a result area: more than two eightbytes."""
    var total = 0
    for t in rs:
        total += words(t)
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


def stack_bytes_of(
    names: List[String], types: Dict[String, Type], hidden: Bool
) -> Int:
    """The stack bytes of the values `names`, with a value that the
    function does not define counting as 16 bytes."""
    var p = Place(1 if hidden else 0, 0, 0)
    for n in names:
        var t = types.get(n)
        if t:
            p = p.next(t.value())
        else:
            p = Place(p.gp, p.xmm, p.stack + 16)
    return align16(p.stack)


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


def check_tail_calls(
    context: FuncContext, f: Func, types: Dict[String, Type]
) raises:
    """Checks the stack bytes and the markers of each tail call."""
    var hidden = results_in_memory(f.results)
    var params = List[Type](capacity=len(f.params))
    for x in f.params:
        params.append(x.ty.copy())
    var incoming = stack_bytes(hidden, params)
    for p in f.body.parts():
        if p.kind != OP:
            continue
        var o = f.body.op_at(p)
        if o.name == TAIL_CALL:
            var callee = callee_of(o)
            if not callee:
                continue
            var sym = callee.value()
            var bytes = stack_bytes_of(o.operands, types, hidden)
            if bytes > incoming:
                raise Error(
                    String(
                        "tail_call @",
                        sym,
                        " passes arguments of ",
                        bytes,
                        " stack bytes, more than the ",
                        incoming,
                        " bytes of @",
                        f.name,
                        "'s incoming stack arguments",
                    )
                )
            var attrs = context.symbols.func_result_attrs.get(sym)
            if attrs and not markers_ok(f, attrs.value().copy()):
                raise Error(
                    String(
                        "tail_call @",
                        sym,
                        " does not mark its results as @",
                        f.name,
                        " marks its own",
                    )
                )
        elif o.name == TAIL_CALL_INDIRECT:
            if len(o.operands) == 0:
                continue
            var rest = List[String](capacity=len(o.operands) - 1)
            for i in range(1, len(o.operands)):
                rest.append(o.operands[i])
            var bytes = stack_bytes_of(rest, types, hidden)
            if bytes > incoming:
                raise Error(
                    String(
                        "tail_call_indirect passes arguments of ",
                        bytes,
                        " stack bytes, more than the ",
                        incoming,
                        " bytes of @",
                        f.name,
                        "'s incoming stack arguments",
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
