"""Tests of monk_ir.summary: the tests of funk's `summary.rs`."""

from std.testing import assert_equal, TestSuite

from monk_ir.summary import components


def test_components_come_callees_first() raises:
    # 0 -> 1 <-> 2 -> 3, and 4 alone.
    var edges: List[List[Int]] = [[1], [2], [1, 3], [], []]
    var comps = components(edges)
    var want: List[List[Int]] = [[3], [1, 2], [0], [4]]
    assert_equal(len(comps), len(want))
    for i in range(len(comps)):
        sort(comps[i])
        assert_equal(comps[i], want[i])


def test_a_long_chain_takes_no_stack_per_call() raises:
    var n = 200_000
    var edges = List[List[Int]]()
    for v in range(n):
        if v + 1 < n:
            edges.append([v + 1])
        else:
            edges.append([0])
    var comps = components(edges)
    assert_equal(len(comps), 1)
    assert_equal(len(comps[0]), n)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
