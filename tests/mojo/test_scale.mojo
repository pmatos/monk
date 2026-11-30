"""Large modules are checked in time linear in their size. Each input here
takes well under a second; a lookup that scans every block, or a dominance
query that walks the dominator tree, would take minutes. The port of funk's
`crates/funk-ir/tests/scale.rs`."""

from std.testing import assert_equal, assert_true, TestSuite
from std.time import perf_counter_ns

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.verify.module import verify

comptime L = LocRef(0)
"""The location of every op."""


def chain(blocks: Int, uses: Int) -> Module:
    """`@f` with `blocks` blocks in a chain, joined by an unregistered
    branch, and `uses` uses in the last block of a value that the entry
    defines."""
    var entry = Block("b0").op(
        Op("const", L).attr(Attr.int(1)).result("v", int_type(32))
    )
    var f = Func("f").result(int_type(32))
    for k in range(1, blocks):
        entry = entry^.op(Op("toy.br", L).succ(String("b", k), List[String]()))
        f = f^.block(entry^)
        entry = Block(String("b", k))
    for j in range(uses):
        entry = entry^.op(
            Op("add", L)
            .operand("v")
            .operand("v")
            .result(String("u", j), int_type(32))
        )
    var m = Module()
    _ = m.locs.push(Location.unknown())
    return m^.func(f^.block(entry^.op(Op("ret", L).operand("v"))))


def test_long_chains_of_blocks_and_deep_dominance_verify_in_linear_time() raises:
    var blocks = 60_000
    var uses = 60_000
    var m = chain(blocks, uses)
    var start = perf_counter_ns()
    var ds = verify(m, core_registry())
    var secs = (perf_counter_ns() - start) // 1_000_000_000
    var head = String()
    for i in range(min(3, len(ds))):
        head += String(ds[i], "\n")
    # Each `toy.br` is unregistered, and its word is outside the module's
    # dialect set, which the function's one diagnostic of the set says.
    assert_equal(len(ds), blocks, head)
    for i in range(blocks - 1):
        assert_equal(ds[i].message, "op toy.br is not registered", head)
    ref last = ds[blocks - 1]
    assert_true("a word of the dialect toy" in last.message, String(last))
    assert_true(secs < 20, String("took ", secs, " s"))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
