"""The blocks of a function on a cycle of its branches: `looping` of funk's
`lower/alloca.rs`, in a file of its own so that the driver builds the
lowering context's set without importing the `alloca` lowering, which
imports the context.
"""

from std.collections import Dict, Set

from monk_ir.ir.module import Func

from monk_x86_64.lower.stack import components, cyclic


def looping(f: Func) -> Set[String]:
    """The labels of the blocks of `f` that lie on a cycle of its branches,
    so that their ops may run more than once per call; empty when `f` has
    no op that asks: an `alloca`, or a call, which makes a slot for an
    `sret` result as an `alloca` does (`lower/byvalue.mojo`)."""
    ref blocks = f.body.blocks
    var any = False
    for b in blocks:
        for o in b.ops:
            if (
                o.name == "alloca"
                or o.name == "call"
                or o.name == "call_indirect"
            ):
                any = True
    var out = Set[String]()
    if not any:
        return out^
    var index = Dict[String, Int]()
    for i in range(len(blocks)):
        if blocks[i].label not in index:
            index[blocks[i].label] = i
    var edges = List[List[Int]](capacity=len(blocks))
    for b in blocks:
        var e = List[Int]()
        for o in b.ops:
            for s in o.succs:
                var j = index.get(s.label)
                if j:
                    e.append(j.value())
        edges.append(e^)
    for members in components(edges):
        if cyclic(members, edges):
            for i in members:
                out.add(blocks[i].label)
    return out^
