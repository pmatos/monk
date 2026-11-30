"""The control-flow graph of a function, reachability and dominance
(`lean/Koan/Validation/Dominance.lean`). The port of funk's
`verify/cfg.rs`.

The nodes are the labels of the function's top-level blocks, and an edge
goes from a block to each successor of its ops. Block `a` dominates block
`b` when every path from the entry to `b` passes through `a`. Dominators
are computed with the algorithm of Cooper, Harvey and Kennedy, and the
dominator tree is numbered in depth-first order, so that `a` dominates `b`
when `b`'s interval lies inside `a`'s. A block that the entry does not
reach is dominated by every block, as the spec's definition
(`¬ ReachesAvoiding a b`) gives.
"""

from std.collections import Dict

from monk_ir.ir.module import Func

comptime NONE = -1
"""No node: a node that the entry does not reach has no postorder position
and no dominator."""


struct Cfg(Movable):
    """The graph of a function, over its labels."""

    var index: Dict[String, Int]
    """The node of each label: its first block's."""
    var post: List[Int]
    """The position of each node in a postorder, or NONE if unreachable."""
    var enter: List[Int]
    """When the walk of the dominator tree enters each reachable node."""
    var leave: List[Int]
    """When the walk of the dominator tree leaves each reachable node."""

    def __init__(out self, f: Func):
        """The graph of `f`."""
        self.index = Dict[String, Int]()
        for b in f.body.blocks:
            if b.label not in self.index:
                self.index[b.label] = len(self.index)
        var n = len(self.index)
        var succs = List[List[Int]](length=n, fill=List[Int]())
        for b in f.body.blocks:
            var from_ = self.index.get(b.label).value()
            for o in b.ops:
                for s in o.succs:
                    var to = self.index.get(s.label)
                    if to:
                        succs[from_].append(to.value())
        var order = List[Int]()
        self.post = postorder(succs, n, order)
        var idom = dominators(succs, self.post, order, n)
        self.enter = List[Int](length=n, fill=0)
        self.leave = List[Int](length=n, fill=0)
        number_tree(idom, self.post, self.enter, self.leave)

    def reachable(self, l: String) -> Bool:
        """Whether the entry reaches the block labelled `l`."""
        var i = self.index.get(l)
        return Bool(i) and self.post[i.value()] != NONE

    def dominates(self, a: String, b: String) -> Bool:
        """Whether the block labelled `a` dominates the block labelled
        `b`."""
        if a == b:
            return True
        var x = self.index.get(a)
        var y = self.index.get(b)
        if not x or not y:
            return not self.reachable(b)
        if self.post[y.value()] == NONE:
            return True
        if self.post[x.value()] == NONE:
            return False
        return (
            self.enter[x.value()] <= self.enter[y.value()]
            and self.leave[y.value()] <= self.leave[x.value()]
        )


def number_tree(
    idom: List[Int], post: List[Int], mut enter: List[Int], mut leave: List[Int]
):
    """Numbers the dominator tree of the reachable nodes in depth-first
    order: when the walk enters each node, and when it leaves it."""
    var n = len(idom)
    if n == 0:
        return
    var children = List[List[Int]](length=n, fill=List[Int]())
    for x in range(n):
        if x != idom[x] and post[x] != NONE:
            children[idom[x]].append(x)
    var clock = 0
    var nodes: List[Int] = [0]
    var nexts: List[Int] = [0]
    enter[0] = clock
    while len(nodes) > 0:
        var node = nodes.pop()
        var next = nexts.pop()
        clock += 1
        if next < len(children[node]):
            var child = children[node][next]
            nodes.append(node)
            nexts.append(next + 1)
            enter[child] = clock
            nodes.append(child)
            nexts.append(0)
        else:
            leave[node] = clock


def postorder(
    succs: List[List[Int]], n: Int, mut order: List[Int]
) -> List[Int]:
    """The postorder position of each node that the entry (node 0) reaches,
    or NONE; `order` gets the nodes in postorder."""
    var post = List[Int](length=n, fill=NONE)
    if n == 0:
        return post^
    var seen = List[Bool](length=n, fill=False)
    var nodes: List[Int] = [0]
    var nexts: List[Int] = [0]
    seen[0] = True
    while len(nodes) > 0:
        var node = nodes.pop()
        var next = nexts.pop()
        if next < len(succs[node]):
            var s = succs[node][next]
            nodes.append(node)
            nexts.append(next + 1)
            if not seen[s]:
                seen[s] = True
                nodes.append(s)
                nexts.append(0)
        else:
            post[node] = len(order)
            order.append(node)
    return post^


def dominators(
    succs: List[List[Int]], post: List[Int], order: List[Int], n: Int
) -> List[Int]:
    """Immediate dominators by the iterative algorithm over reverse
    postorder. A node that the entry does not reach is its own."""
    if n == 0:
        return List[Int]()
    var preds = List[List[Int]](length=n, fill=List[Int]())
    for from_ in range(n):
        for to in succs[from_]:
            preds[to].append(from_)
    var idom = List[Int](length=n, fill=NONE)
    idom[0] = 0
    var changed = True
    while changed:
        changed = False
        for k in range(len(order) - 1, -1, -1):
            var b = order[k]
            if b == 0:
                continue
            var new = NONE
            for p in preds[b]:
                if idom[p] == NONE:
                    continue
                if new == NONE:
                    new = p
                else:
                    new = intersect(idom, post, p, new)
            if new != NONE and idom[b] != new:
                idom[b] = new
                changed = True
    for i in range(n):
        if idom[i] == NONE:
            idom[i] = i
    return idom^


def intersect(idom: List[Int], post: List[Int], var a: Int, var b: Int) -> Int:
    """The nearest common dominator of two processed nodes."""
    while a != b:
        while post[a] < post[b]:
            a = idom[a]
        while post[b] < post[a]:
            b = idom[b]
    return a
