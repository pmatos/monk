"""Function summaries: the effects that a call of each function of a
symbol table may have (`lean/Koan/Execution/Summary.lean`,
ADR-2026-11-09-1541). The port of funk's `summary.rs`.

An op's `Effects` are those of its own rule; an op that calls a function
has its callee's too. A function's summary joins what a caller sees of each
op of each function that it reaches through calls, and of the places of
each one's signature, where a call runs its dialect's hooks, such as the
core's copies of `byval` and `sret` aggregates: every effect of those but
control, since a terminator of a callee ends a block of the callee. A
call to an external declaration has every effect but control. Even a call
with no pointer operands can access allocations that escaped at an earlier
call. Without a narrower declaration, the world may allocate in any memory,
and a callback may access its module's globals. The same conservative set
covers an unknown callee. Calls resolve in the table that holds the caller, so
`Summaries(items, reg)` takes the items of one table: a module's, or a
nested module's.

The spec defines each summary by a walk over the functions that one function
reaches, and proves it the least fixpoint of the calls and sound: a function
whose summary leaves out may-UB never ends in UB, and one whose summary
leaves out may produce poison returns no poison on arguments with none. Here
every summary comes from one pass over the call graph's strongly connected
components, callees first: the functions of a component reach each other, so
they share a summary. The pass keeps its path on the heap, so a long chain
of calls or a deep recursion takes no stack per call
(`docs/decisions/rust-ir-and-tools.md#nesting`). A summary is a set, so its
memories are kept in sorted order; the shared cases of
`tests/dialects/effect-summaries.cases` check that each one equals Lean's.
"""

from std.collections import Dict

from monk_ir.effects import Effects
from monk_ir.ir.attr import Type
from monk_ir.ir.body import Op
from monk_ir.ir.module import Func, Item
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import OpShape, OpTypes
from monk_ir.verify.func import all_blocks


@fieldwise_init
struct OpInfo(Movable):
    """What a function's op says of itself: the effects of its own rule,
    and the symbol it calls."""

    var own: Effects
    """The effects of the op's own rule."""
    var callee: Optional[String]
    """The symbol that the op calls, if it calls one."""


def value_types(f: Func) -> Dict[String, Type]:
    """The type of each value of `f`: its first definition, at any
    depth."""
    var types = Dict[String, Type]()
    for d in f.params:
        if d.name not in types:
            types[d.name] = d.ty.copy()
    for b in all_blocks(f.body):
        for d in b.params:
            if d.name not in types:
                types[d.name] = d.ty.copy()
        for o in b.ops:
            for d in o.results:
                if d.name not in types:
                    types[d.name] = d.ty.copy()
    return types^


def op_info(reg: Registry, types: Dict[String, Type], op: Op) -> OpInfo:
    """What `op` says of itself, its operands typed by `types`
    (`Operation.call?` and `Operation.picks`): a tail call calls its callee
    as `call` does, and an op that picks its callee has every effect but
    control beside its own. An op that the registry cannot decode has
    every effect: nothing narrower is known of it."""
    var spec = reg.op(op.name)
    if not spec:
        return OpInfo(Effects.all(), None)
    var operands = List[Type]()
    for x in op.operands:
        var t = types.get(x)
        if not t:
            return OpInfo(Effects.all(), None)
        operands.append(t.value().copy())
    var results = List[Type]()
    for d in op.results:
        results.append(d.ty.copy())
    ref s = spec.value()
    var ty = OpTypes(op.attrs.copy(), operands^, results^)
    var shape: OpShape
    try:
        shape = s.decode(s.name, ty)
    except:
        return OpInfo(Effects.all(), None)
    var own = s.effects(s.name, ty)
    if shape.picks_callee:
        return OpInfo(own.join(Effects.all().caller_view()), None)
    return OpInfo(own^, s.callee(s.name, ty))


def signature_effects(reg: Registry, f: Func) -> Effects:
    """The effects of a call of `f` at the places of its signature
    (`Func.signatureEffects`): the join of what a caller sees of the
    dialect's place effects over each parameter and each result, such as
    the core's copies of `byval` and `sret` aggregates."""
    var e = Effects.pure()
    for i in range(len(f.params)):
        var p = reg.place_effects(f.params[i].ty, f.param_attrs_of(i))
        e = e.join(p.caller_view())
    for i in range(len(f.results)):
        var r = reg.place_effects(f.results[i], f.result_attrs_of(i))
        e = e.join(r.caller_view())
    return e^


def all_ops(f: Func) -> List[Op]:
    """The ops of `f` at any depth, in the spec's order (`Func.allOps`):
    the ops of each block, each block before the blocks of its ops'
    regions."""
    var out = List[Op]()
    for b in all_blocks(f.body):
        for o in b.ops:
            out.append(o.copy())
    return out^


struct Summaries(Copyable, Equatable, Movable):
    """The summaries of the functions of one symbol table."""

    var by_name: Dict[String, Effects]
    """The summary of each function, by its symbol."""

    def __init__(out self, items: List[Item], reg: Registry):
        """The summaries of the functions of the symbol table whose items
        are `items`: those of a `Module`, or of a `NestedModule`. A symbol
        names its first function, as the interpreter finds a callee."""
        var funcs = List[Int]()
        var index = Dict[String, Int]()
        for k in range(len(items)):
            match items[k]:
                case .func(f):
                    if f.name not in index:
                        index[f.name] = len(funcs)
                        funcs.append(k)
                case _:
                    pass
        var own = List[Effects]()
        var edges = List[List[Int]]()
        var names = List[String]()
        for k in funcs:
            match items[k]:
                case .func(f):
                    names.append(f.name)
                    var types = value_types(f)
                    var sees = signature_effects(reg, f)
                    var calls = List[Int]()
                    for op in all_ops(f):
                        var info = op_info(reg, types, op)
                        var e = info.own.copy()
                        if info.callee:
                            var g = index.get(info.callee.value())
                            if g:
                                calls.append(g.value())
                            else:
                                e = e.join(Effects.all())
                        sees = sees.join(e.caller_view())
                    sort(calls)
                    var unique = List[Int]()
                    for c in calls:
                        if len(unique) == 0 or unique[len(unique) - 1] != c:
                            unique.append(c)
                    own.append(sees^)
                    edges.append(unique^)
                case _:
                    pass
        var sums = List[Optional[Effects]](length=len(names), fill=None)
        for comp in components(edges):
            var s = Effects.pure()
            for v in comp:
                s = s.join(own[v])
                for w in edges[v]:
                    if sums[w]:
                        s = s.join(sums[w].value())
            s = s.sorted()
            for v in comp:
                sums[v] = s.copy()
        self.by_name = Dict[String, Effects]()
        for i in range(len(names)):
            self.by_name[names[i]] = sums[i].value().copy()

    def summary(self, name: String) -> Optional[Effects]:
        """The summary of the function that `name` names
        (`SymbolTable.summary`), or `None` when it names no function of
        the table. Lean gives such a symbol the empty summary, but a call of
        it has every effect but control, so a caller that reads a summary
        here must not take `None` for pure: `InFunc.op_effects` gives a
        call its effects."""
        return self.by_name.get(name)

    def in_func(self, f: Func) -> InFunc:
        """What the effects of the ops of the function `f` of the table
        are read with, in place: the types of `f`'s values are found once,
        for every op asked about."""
        return InFunc(value_types(f))

    def __eq__(self, other: Summaries) -> Bool:
        """Whether both give each function the same summary."""
        if len(self.by_name) != len(other.by_name):
            return False
        for e in self.by_name.items():
            var o = other.by_name.get(e.key)
            if not o or o.value() != e.value:
                return False
        return True


@fieldwise_init
struct InFunc(Movable):
    """The types of the values of one function of a table, with which the
    effects of its ops are found in place."""

    var types: Dict[String, Type]
    """The type of each value of the function."""

    def op_effects(self, sums: Summaries, reg: Registry, op: Op) -> Effects:
        """The effects of `op` in place (`SymbolTable.opEffects`): those
        of its own rule and, when it calls a function, its callee's summary
        in `sums`, or every effect but control when its callee names no
        function of the table. An op that the registry cannot decode has
        every effect, control included, since nothing narrower is known of
        it."""
        var info = op_info(reg, self.types, op)
        if not info.callee:
            return info.own.sorted()
        var s = sums.summary(info.callee.value())
        if s:
            return info.own.join(s.value()).sorted()
        return info.own.join(Effects.all().caller_view()).sorted()


comptime UNSEEN = -1
"""A node that Tarjan's walk has not reached."""


def components(edges: List[List[Int]]) -> List[List[Int]]:
    """The strongly connected components of the graph whose node `v` has
    the edges `edges[v]`, each component after every component that it
    reaches (Tarjan's algorithm). The walk keeps its path in a list, not on
    the stack."""
    var n = len(edges)
    var index = List[Int](length=n, fill=UNSEEN)
    var low = List[Int](length=n, fill=0)
    var on_stack = List[Bool](length=n, fill=False)
    var stack = List[Int]()
    var next = 0
    var comps = List[List[Int]]()
    var path_node = List[Int]()
    var path_edge = List[Int]()
    for root in range(n):
        if index[root] != UNSEEN:
            continue
        index[root] = next
        low[root] = next
        next += 1
        stack.append(root)
        on_stack[root] = True
        path_node.append(root)
        path_edge.append(0)
        while len(path_node) > 0:
            var top = len(path_node) - 1
            var v = path_node[top]
            var i = path_edge[top]
            if i < len(edges[v]):
                var w = edges[v][i]
                path_edge[top] = i + 1
                if index[w] == UNSEEN:
                    index[w] = next
                    low[w] = next
                    next += 1
                    stack.append(w)
                    on_stack[w] = True
                    path_node.append(w)
                    path_edge.append(0)
                elif on_stack[w]:
                    low[v] = min(low[v], index[w])
                continue
            _ = path_node.pop()
            _ = path_edge.pop()
            if len(path_node) > 0:
                var u = path_node[len(path_node) - 1]
                low[u] = min(low[u], low[v])
            if low[v] == index[v]:
                var comp = List[Int]()
                while len(stack) > 0:
                    var w = stack.pop()
                    on_stack[w] = False
                    comp.append(w)
                    if w == v:
                        break
                comps.append(comp^)
    return comps^
