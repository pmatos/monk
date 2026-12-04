"""The function that a `call` names: the part of funk's `lower/call.rs`
that the frame reads, in a file of its own so that `frame` does not import
the lowering context that holds a frame.
"""

from std.collections import Set

from monk_ir.ir.attr import SYM, Attr
from monk_ir.ir.body import Def, Op
from monk_ir.ir.module import Func, Module

from monk_x86_64.width import MarkedInt


def callee(op: Op) -> Optional[String]:
    """The function that `op` calls, if it is a `call`."""
    if op.name == "call" and len(op.attrs) == 1 and op.attrs[0].kind() == SYM:
        return op.attrs[0].text()
    return None


@fieldwise_init
struct Callee(Copyable, Movable):
    """The information a native call needs from the callee's signature.
    A definition has a local call-graph index. A declaration has none."""

    var index: Optional[Int]
    var extensions: List[Optional[MarkedInt]]
    var variadic: Bool
    var fixed: Int
    """How many fixed parameters the signature lists."""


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
                len(f.params),
            )
    for item in m.items:
        match item:
            case .extern_(e):
                if e.name not in out:
                    out[e.name] = Callee(
                        None,
                        param_extensions(e.params, e.param_attrs),
                        e.variadic,
                        len(e.params),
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
