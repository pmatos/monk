"""Helpers of the tests of the generators: a module's own functions, the
blocks and ops of a function, at the top or at any depth (funk's
`Module::funcs` and the walks of its tests), and whether a function is a
bounded recursion."""

from monk_ir.ir.body import BLOCK, OP, Block, Op
from monk_ir.ir.module import Func, Module


def funcs(m: Module) -> List[Func]:
    """The module's own functions, in order. Those of a nested module are
    not among them."""
    var out = List[Func]()
    for item in m.items:
        match item:
            case .func(f):
                out.append(f.copy())
            case _:
                pass
    return out^


def top_ops(f: Func) -> List[Op]:
    """The ops of the function's own blocks, in order."""
    var out = List[Op]()
    for b in f.body.blocks:
        for o in b.ops:
            out.append(o.copy())
    return out^


def blocks(f: Func) -> List[Block]:
    """Every block of `f`, at any depth."""
    var out = List[Block]()
    for p in f.body.parts():
        if p.kind == BLOCK:
            out.append(f.body.block_at(p.region, p.block))
    return out^


def all_ops(f: Func) -> List[Op]:
    """Every op of `f`, at any depth."""
    var out = List[Op]()
    for p in f.body.parts():
        if p.kind == OP:
            out.append(f.body.op_at(p))
    return out^


def recursion(name: String) -> Bool:
    """Whether `name` is a bounded recursion's: `.self`, `.even` or `.odd`."""
    return ".self" in name or ".even" in name or ".odd" in name
