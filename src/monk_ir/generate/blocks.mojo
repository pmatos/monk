"""The blocks of a generated function and the branches between them (`br`
and `cond_br`, pmatos/funk#19): the port of funk's `generate/blocks.rs`.

A function has one block, or a chain of several: each block but the last
ends in a branch to the next, so the entry reaches every block, as
validation requires (ADR-2026-10-30-0817). A `cond_br` also goes to any
block but the entry: back to an earlier one or to itself, which makes a
loop, or forward, past the next, which makes a join. The last block returns.
A chain may also have a trap: a block after the last that ends in
`unreachable` (pmatos/funk#228), which one branch of the chain goes to, so some runs
reach it, which is UB, and others pass it by. Every block but the entry may
take arguments, and each branch passes values of their types: values in
scope, often the block's own arguments in another order, or new ones.

A block's ops may call any function of the module (`calls.mojo`) and, in a
module that may hold them, be the pointer and memory ops of `pointers.mojo`
(#97), whose pointers are in scope as values are. The
last block returns the values of the function's result types, which were
chosen with its symbol.

A value is in scope in a block when its definition dominates it
(`Func.InScope`): the function's parameters, the definitions of every block
that dominates it, and those of the block itself before the use. Dominance
is decided as the spec defines it, by whether the entry reaches a block once
the other is removed (`Func.Dominates`). A block dominates only blocks after
it in the chain, so the blocks are filled in order.
"""

from monk_ir.dialects.core.types import int_type
from monk_ir.dialects.core.types import memory as memory_of
from monk_ir.generate.body import Body
from monk_ir.generate.calls import call
from monk_ir.generate.define import define, value
from monk_ir.generate.draw import name, pick, width
from monk_ir.generate.pointers import memory_op
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Type
from monk_ir.ir.body import Def, Op
from monk_ir.ir.module import Func


def build(mut rng: Rng, mut body: Body, var f: Func) -> Func:
    """The blocks of `f`, whose parameters `body` holds, with their
    branches and the `ret` of `f`'s results that ends the last one."""
    var n: Int
    if rng.one_in(3):
        n = 1
    else:
        n = 2 + Int(rng.below(4))
    var trap = n > 1 and rng.one_in(4)
    var total = n + (1 if trap else 0)
    var labels = List[String]()
    while len(labels) < total:
        var l = name(rng, False)
        if l not in labels:
            labels.append(l^)
    var params = List[List[Def]]()
    for k in range(total):
        var count: UInt64 = 0
        if k != 0 and k != n:
            count = rng.below(4)
        var ps = List[Def]()
        for _ in range(Int(count)):
            var t: Type
            if len(ps) > 0 and rng.one_in(2):
                t = ps[len(ps) - 1].ty.copy()
            else:
                t = arg_type(rng, body)
            var v = body.fresh_name(rng)
            ps.append(Def(v^, t^))
        params.append(ps^)
    var exits = List[List[Int]]()
    for k in range(n - 1):
        exits.append(exit(rng, k, n))
    while len(exits) < total:
        exits.append(List[Int]())
    if trap:
        var k = Int(rng.below(UInt64(n - 1)))
        to_trap(rng, exits[k], k, n)
    var fparams = body.values.copy()
    var defs = List[List[Def]]()
    var pointer_defs = List[List[Def]]()
    for k in range(total):
        body.values = fparams.copy()
        body.pointers = List[Def]()
        for d in range(len(defs)):
            if dominates(exits, d, k):
                body.values.extend(defs[d].copy())
                body.pointers.extend(pointer_defs[d].copy())
        body.values.extend(params[k].copy())
        body.ops = List[Op]()
        for _ in range(Int(rng.below(4))):
            if len(body.funcs) > 0 and rng.one_in(5):
                call(rng, body)
                continue
            if body.memory_ops and rng.one_in(3):
                memory_op(rng, body)
                continue
            var t: Type
            if len(body.values) > 0 and rng.one_in(2):
                t = body.values[pick(rng, len(body.values))].ty.copy()
            else:
                t = int_type(width(rng, body.widths))
            _ = define(rng, body, t)
        var term: Op
        if k == n:
            term = Op("unreachable", body.loc(rng))
        elif k == n - 1:
            term = ret(rng, body, f)
        else:
            term = branch(rng, body, exits[k], labels, params)
        var block = body.take_block(labels[k], params[k], term^)
        var ds = params[k].copy()
        var ps = List[Def]()
        for op in block.ops:
            for d in op.results:
                if memory_of(d.ty):
                    ps.append(d.copy())
                else:
                    ds.append(d.copy())
        defs.append(ds^)
        pointer_defs.append(ps^)
        f = f^.block(block^)
    return f^


def arg_type(mut rng: Rng, body: Body) -> Type:
    """The type of a block argument: often one that a parameter of the
    function has."""
    if len(body.values) > 0 and rng.one_in(2):
        return body.values[pick(rng, len(body.values))].ty.copy()
    return int_type(width(rng, body.widths))


def exit(mut rng: Rng, k: Int, n: Int) -> List[Int]:
    """Where block `k` of `n` goes: to the next block, and for a `cond_br`
    to any block but the entry too, in either order."""
    if rng.one_in(3):
        return [k + 1]
    var other = 1 + Int(rng.below(UInt64(n - 1)))
    if rng.one_in(2):
        return [k + 1, other]
    return [other, k + 1]


def to_trap(mut rng: Rng, mut targets: List[Int], k: Int, n: Int):
    """Makes `targets`, the exits of block `k` of a chain of `n`, go to the
    trap after the chain too: a `br` to the next block becomes a `cond_br`
    to it and to the trap, in either order, and a `cond_br` sends its other
    successor to the trap. The next block stays a target, so the chain still
    reaches every block."""
    if len(targets) == 1:
        var at = Int(rng.below(2))
        targets.insert(at, n)
        return
    var first: Bool
    if targets[0] == targets[1]:
        first = rng.one_in(2)
    else:
        first = targets[0] != k + 1
    targets[0 if first else 1] = n


def dominates(exits: List[List[Int]], a: Int, b: Int) -> Bool:
    """Whether block `a` dominates block `b`: they are one block, or the
    entry does not reach `b` once `a` is removed. `exits[k]` are the
    successors of block `k`, one entry for each block; the last block and
    the trap have none."""
    if a == b:
        return True
    var seen = List[Bool](length=len(exits), fill=False)
    var stack = List[Int]()
    if a != 0:
        seen[0] = True
        stack.append(0)
    while len(stack) > 0:
        var x = stack.pop()
        for y in exits[x]:
            if y != a and not seen[y]:
                seen[y] = True
                stack.append(y)
    return not seen[b]


def shuffled(mut rng: Rng, own: List[Def]) -> List[String]:
    """`own`, the arguments of a block that a branch goes back to, passed to
    it again: rotated among the arguments of each type, which permutes
    them, or each one of its type, which may pass one to several."""
    var shift = Int(rng.below(UInt64(len(own))))
    var rotate = rng.one_in(2)
    var args = List[String](capacity=len(own))
    for i in range(len(own)):
        var same = List[Int]()
        for j in range(len(own)):
            if own[j].ty == own[i].ty:
                same.append(j)
        var j: Int
        if rotate:
            var at = 0
            while same[at] != i:
                at += 1
            j = same[(at + shift) % len(same)]
        else:
            j = same[pick(rng, len(same))]
        args.append(own[j].name)
    return args^


def branch(
    mut rng: Rng,
    mut body: Body,
    targets: List[Int],
    labels: List[String],
    params: List[List[Def]],
) -> Op:
    """The branch to `targets`: `br` to one, or `cond_br` on an `i1` to
    two, each passing a value of the right type for each of its
    arguments."""
    var loc = body.loc(rng)
    var op: Op
    if len(targets) == 1:
        op = Op("br", loc)
    else:
        op = Op("cond_br", loc).operand(value(rng, body, int_type(1)))
    for t in targets:
        ref own = params[t]
        var in_scope = True
        for p in own:
            if p not in body.values:
                in_scope = False
        var args: List[String]
        if len(own) > 0 and in_scope and rng.one_in(2):
            args = shuffled(rng, own)
        else:
            args = List[String]()
            for p in own:
                args.append(value(rng, body, p.ty))
        op = op^.succ(labels[t], args^)
    return op^


def ret(mut rng: Rng, mut body: Body, f: Func) -> Op:
    """The `ret` of the last block: a value of each of `f`'s result
    types."""
    var op = Op("ret", body.loc(rng))
    for t in f.results:
        var have = body.of_type(t)
        var v: String
        if len(have) > 0 and rng.one_in(2):
            v = have[pick(rng, len(have))]
        else:
            v = define(rng, body, t)
        op = op^.operand(v)
    return op^
