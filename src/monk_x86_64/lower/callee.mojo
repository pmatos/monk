"""The function that a `call` names: the part of funk's `lower/call.rs`
that the frame reads, in a file of its own so that `frame` does not import
the lowering context that holds a frame.
"""

from std.collections import Set

from monk_ir.dialects.core.call import byval_site, matches_types
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import SYM, Attr, Type
from monk_ir.ir.body import Def, Op
from monk_ir.ir.module import Func, FuncType, Module
from monk_ir.registry.spec import MemEntries

from monk_x86_64.abi.aggregate import classify
from monk_x86_64.abi.layout import ByValue
from monk_x86_64.width import MarkedInt


def callee(op: Op) -> Optional[String]:
    """The function that `op` calls, if it is a `call`: its first
    attribute, which only markers `byval(i, @L)` of extra operands may
    follow (#53's stage 7b)."""
    if op.name != "call" or len(op.attrs) < 1 or op.attrs[0].kind() != SYM:
        return None
    for i in range(1, len(op.attrs)):
        if not byval_site(op.attrs[i]):
            return None
    return op.attrs[0].text()


def site_index(a: Attr) -> Optional[Int]:
    """The operand that a call's marker `byval(i, @L)` marks, if `i` is
    small enough to be one."""
    var args = a.app_args("byval")
    if not args or len(args.value()) != 2:
        return None
    var i = args.value()[0].as_integer()
    if not i or i.value().is_negative() or not i.value().fits_signed(32):
        return None
    var n = 0
    for b in i.value().magnitude_digits().as_bytes():
        n = n * 10 + Int(b) - 48
    return n


struct Callee(Copyable, Movable):
    """The information a native call needs from the callee's signature.
    A definition has a local call-graph index. A declaration has none, and
    `nocallback` holds its promise never to call back into the module.
    `byval` and `sret` say how each aggregate that passes by value passes
    (ADR-2026-11-09-1550), and `problem` why one cannot."""

    var index: Optional[Int]
    var extensions: List[Optional[MarkedInt]]
    var variadic: Bool
    var signature: FuncType
    var nocallback: Bool
    var byval: List[Optional[ByValue]]
    """For each fixed parameter, how its aggregate passes when it is
    marked `byval`."""
    var sret: Optional[ByValue]
    """How the aggregate of an `sret` result comes back."""
    var problem: Optional[String]
    """Why the backend cannot pass a marked aggregate of the signature."""

    def __init__(
        out self,
        index: Optional[Int],
        var extensions: List[Optional[MarkedInt]],
        variadic: Bool,
        var signature: FuncType,
        nocallback: Bool,
        markers: Markers = Markers(),
    ):
        self.index = index
        self.extensions = extensions^
        self.variadic = variadic
        self.signature = signature^
        self.nocallback = nocallback
        self.byval = markers.byval.copy()
        self.sret = markers.sret.copy()
        self.problem = markers.problem.copy()

    def aggregates(self) -> Bool:
        """Whether an aggregate passes by value to or from this callee."""
        if self.sret or self.problem:
            return True
        for b in self.byval:
            if b:
                return True
        return False

    def checked(self) raises:
        """Raises why the backend cannot pass a marked aggregate of the
        signature, if it cannot."""
        if self.problem:
            raise Error(self.problem.value())

    def accepts(self, op: Op) -> Bool:
        """Whether the `call_indirect` site `op` may pick this callee: its
        written params are this callee's parameter types, followed by any
        others when it is variadic, and its results are this callee's."""
        return matches_types(
            op.attrs[0], "params", self.signature.params, 0, self.variadic
        ) and matches_types(op.attrs[1], "results", self.signature.results, 0)

    def at_site(
        self, op: Op, layouts: Layouts
    ) raises -> List[Optional[ByValue]]:
        """How each operand of the call `op` of this callee passes when it
        passes an aggregate by value: a fixed parameter by its `byval`
        marker, an extra operand of a variadic declaration by the call's
        `byval(i, @L)` (#53's stage 7b), as a `byval` parameter does.
        Raises for a marker that validation rejects."""
        var out = self.byval.copy()
        while len(out) < len(op.operands):
            out.append(None)
        var fixed = len(self.signature.params)
        for k in range(1, len(op.attrs)):
            var i = site_index(op.attrs[k])
            if not i:
                raise Error("a call's marker is not byval(i, @L)")
            var n = i.value()
            if (
                self.index
                or not self.variadic
                or n < fixed
                or n >= len(op.operands)
            ):
                raise Error(
                    String(
                        "a call marks operand ",
                        n,
                        " byval, which is not an extra operand of a",
                        " variadic declaration",
                    )
                )
            if out[n]:
                raise Error(String("a call marks operand ", n, " twice"))
            var name = op.attrs[k].app_args("byval").value()[1].text()
            out[n] = layouts.by_value(name, False)
        return out^

    def marked(self) -> Bool:
        """Whether a caller extends one of this callee's arguments."""
        for ext in self.extensions:
            if ext:
                return True
        return False

    def conventional(self) -> Bool:
        """Whether a call through a pointer must compare with this callee to
        call it by its own convention: a caller extends one of its
        arguments, or an aggregate passes by value."""
        return self.marked() or self.aggregates()


@fieldwise_init
struct Markers(Copyable, Movable):
    """The aggregates of a signature that pass by value."""

    var byval: List[Optional[ByValue]]
    """For each parameter, its aggregate's passing when it is `byval`."""
    var sret: Optional[ByValue]
    """The aggregate of an `sret` result."""
    var problem: Optional[String]
    """Why one of them cannot pass."""

    def __init__(out self):
        """No marker."""
        self.byval = List[Optional[ByValue]]()
        self.sret = None
        self.problem = None


struct Layouts(Copyable, Movable):
    """The layouts of a module's own table, the first with each symbol, as
    `SymbolTable.layout` finds it, and its data layout."""

    var by_name: Dict[String, Aggregate]
    var entries: MemEntries

    def __init__(out self, m: Module):
        self.by_name = Dict[String, Aggregate]()
        self.entries = MemEntries(m.layout.copy())
        for item in m.items:
            match item:
                case .aggregate(a):
                    if a.name not in self.by_name:
                        self.by_name[a.name] = a.copy()
                case _:
                    pass

    def by_value(self, name: String, result: Bool) raises -> ByValue:
        """How the aggregate of the layout `name` passes, as an argument or
        as a `result`."""
        var a = self.by_name.get(name)
        if not a:
            raise Error(String("no layout @", name, " to pass by value"))
        ref l = a.value()
        var classes = classify(l, self.entries, result)
        return ByValue(classes^, Int(l.size), Int(l.align))


def marker(attrs: List[Attr], word: String) -> Optional[String]:
    """The layout that a `byval(@L)` or `sret(@L)` marker among `attrs`
    names, for `word` `byval` or `sret`."""
    for a in attrs:
        var args = a.app_args(word)
        if args and len(args.value()) == 1 and args.value()[0].kind() == SYM:
            return args.value()[0].text()
    return None


def markers(
    params: List[Def],
    param_attrs: List[List[Attr]],
    results: Int,
    result_attrs: List[List[Attr]],
    layouts: Layouts,
) -> Markers:
    """How each marked aggregate of a signature passes: a `byval`
    parameter, and an `sret` result, which validation makes the one
    result (#53, Q3 A)."""
    var out = Markers()
    try:
        for i in range(len(params)):
            var by: Optional[ByValue] = None
            if i < len(param_attrs):
                var name = marker(param_attrs[i], "byval")
                if name:
                    by = layouts.by_value(name.value(), False)
            out.byval.append(by^)
        for i in range(len(result_attrs)):
            var name = marker(result_attrs[i], "sret")
            if name:
                if results != 1:
                    raise Error("an sret result is a function's one result")
                out.sret = layouts.by_value(name.value(), True)
    except e:
        out.problem = String(e)
    return out^


def param_extensions(
    params: List[Def], attrs: List[List[Attr]]
) -> List[Optional[MarkedInt]]:
    """The marked fixed parameters, indexed in the order the caller supplies them.
    """
    var out = List[Optional[MarkedInt]]()
    for i in range(min(len(params), len(attrs))):
        out.append(MarkedInt.of_type(params[i].ty, attrs[i]))
    return out^


def targets(m: Module, funcs: List[Func]) -> Dict[String, Callee]:
    """First-definition symbol resolution in the module's own table."""
    var out = Dict[String, Callee]()
    var layouts = Layouts(m)
    for i in range(len(funcs)):
        ref f = funcs[i]
        if f.name not in out:
            out[f.name] = Callee(
                i,
                param_extensions(f.params, f.param_attrs),
                False,
                f.func_type(),
                False,
                markers(
                    f.params,
                    f.param_attrs,
                    len(f.results),
                    f.result_attrs,
                    layouts,
                ),
            )
    for item in m.items:
        match item:
            case .extern_(e):
                if e.name not in out:
                    var params = List[Type]()
                    for param in e.params:
                        params.append(param.ty.copy())
                    out[e.name] = Callee(
                        None,
                        param_extensions(e.params, e.param_attrs),
                        e.variadic,
                        FuncType(params^, e.results.copy()),
                        e.nocallback,
                        markers(
                            e.params,
                            e.param_attrs,
                            len(e.results),
                            e.result_attrs,
                            layouts,
                        ),
                    )
            case _:
                pass
    return out^


def address_taken(m: Module) -> Set[String]:
    """Static candidates for callbacks through escaped pointers. A function
    address originates in a funcaddr or an address in a global initializer.
    Only the current module's function table is lowered."""
    var taken = Set[String]()
    for item in m.items:
        match item:
            case .global_(g):
                for piece in g.init:
                    match piece:
                        case .addr(a):
                            taken.add(a.sym)
                        case _:
                            pass
            case .func(f):
                for block in f.body.blocks:
                    for op in block.ops:
                        if (
                            op.name == "funcaddr"
                            and len(op.attrs) == 1
                            and op.attrs[0].kind() == SYM
                        ):
                            taken.add(op.attrs[0].text())
            case _:
                pass
    return taken^
