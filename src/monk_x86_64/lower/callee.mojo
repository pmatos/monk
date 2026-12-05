"""The function that a `call` names: the part of funk's `lower/call.rs`
that the frame reads, in a file of its own so that `frame` does not import
the lowering context that holds a frame.
"""

from std.collections import Set

from monk_ir.dialects.core.call import matches_types
from monk_ir.ir.attr import SYM, Attr, Type
from monk_ir.ir.body import Def, Op
from monk_ir.ir.module import Func, FuncType, Module

from monk_x86_64.width import MarkedInt


def callee(op: Op) -> Optional[String]:
    """The function that `op` calls, if it is a `call`."""
    if op.name == "call" and len(op.attrs) == 1 and op.attrs[0].kind() == SYM:
        return op.attrs[0].text()
    return None


@fieldwise_init
struct Callee(Copyable, Movable):
    """The information a native call needs from the callee's signature.
    A definition has a local call-graph index. A declaration has none, and
    `nocallback` holds its promise never to call back into the module."""

    var index: Optional[Int]
    var extensions: List[Optional[MarkedInt]]
    var variadic: Bool
    var signature: FuncType
    var nocallback: Bool

    def accepts(self, op: Op) -> Bool:
        """Whether the `call_indirect` site `op` may pick this callee: its
        written params are this callee's parameter types, followed by any
        others when it is variadic, and its results are this callee's."""
        return matches_types(
            op.attrs[0], "params", self.signature.params, 0, self.variadic
        ) and matches_types(op.attrs[1], "results", self.signature.results, 0)

    def marked(self) -> Bool:
        """Whether a caller extends one of this callee's arguments."""
        for ext in self.extensions:
            if ext:
                return True
        return False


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
    for i in range(len(funcs)):
        ref f = funcs[i]
        if f.name not in out:
            out[f.name] = Callee(
                i,
                param_extensions(f.params, f.param_attrs),
                False,
                f.func_type(),
                False,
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
