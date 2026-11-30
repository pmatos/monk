"""Tests of monk_ir.verify.cfg: the tests of funk's `verify/cfg.rs`."""

from std.testing import assert_equal, TestSuite

from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func
from monk_ir.verify.cfg import Cfg


def graph(edges: List[List[Int]]) -> Func:
    """A function whose block `i` branches to the blocks `edges[i]`."""
    var f = Func("g")
    for i in range(len(edges)):
        var op = Op("toy.br", LocRef(0))
        for t in edges[i]:
            op = op^.succ(String("b", t), List[String]())
        f = f^.block(Block(String("b", i)).op(op^))
    return f^


def reaches_avoiding(edges: List[List[Int]], a: Int, b: Int) -> Bool:
    """`ReachesAvoiding` as the spec defines it."""
    if a == 0:
        return False
    var seen = List[Bool](length=len(edges), fill=False)
    var stack: List[Int] = [0]
    seen[0] = True
    while len(stack) > 0:
        var x = stack.pop()
        for y in edges[x]:
            if y != a and not seen[y]:
                seen[y] = True
                stack.append(y)
    return seen[b]


struct XorShift(Movable):
    """The tests' generator of pseudo-random numbers."""

    var seed: UInt64

    def __init__(out self):
        """The generator of funk's test."""
        self.seed = 0x9E3779B97F4A7C15

    def next(mut self, m: UInt64) -> UInt64:
        """A number below `m`."""
        self.seed ^= self.seed << 13
        self.seed ^= self.seed >> 7
        self.seed ^= self.seed << 17
        return self.seed % m


def test_dominance_matches_the_spec_on_random_graphs() raises:
    var rng = XorShift()
    for _ in range(500):
        var n = 1 + Int(rng.next(9))
        var edges = List[List[Int]]()
        for _ in range(n):
            var tos = List[Int]()
            var k = rng.next(4)
            for _ in range(k):
                tos.append(Int(rng.next(UInt64(n))))
            edges.append(tos^)
        var f = graph(edges)
        var cfg = Cfg(f)
        for a in range(n):
            assert_equal(
                cfg.reachable(String("b", a)),
                a == 0 or reaches_avoiding(edges, n + 1, a),
            )
            for b in range(n):
                var spec = a == b or not reaches_avoiding(edges, a, b)
                assert_equal(
                    cfg.dominates(String("b", a), String("b", b)),
                    spec,
                    String(a, " ", b),
                )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
