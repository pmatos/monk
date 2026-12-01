"""The test inside funk's `generate/blocks.rs`: dominance as the spec
defines it."""

from std.testing import TestSuite, assert_true

from monk_ir.generate.blocks import dominates


def doms(exits: List[List[Int]], b: Int) -> List[Int]:
    """The blocks that dominate `b`."""
    var out = List[Int]()
    for a in range(5):
        if dominates(exits, a, b):
            out.append(a)
    return out^


def test_dominance_is_the_spec_s_on_a_chain_with_a_loop_and_a_join() raises:
    # 0 -> 1; 1 -> 2 or back to 1; 2 -> 3 or on to 4; 3 -> 4.
    var exits: List[List[Int]] = [[1], [2, 1], [3, 4], [4], List[Int]()]
    assert_true(doms(exits, 0) == [0])
    assert_true(doms(exits, 1) == [0, 1])
    assert_true(doms(exits, 2) == [0, 1, 2])
    assert_true(doms(exits, 3) == [0, 1, 2, 3])
    assert_true(doms(exits, 4) == [0, 1, 2, 4])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
