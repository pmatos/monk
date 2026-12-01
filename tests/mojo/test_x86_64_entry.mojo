"""The tests of funk's `entry/mod.rs`."""

from std.testing import TestSuite, assert_equal

from monk_x86_64.entry.entry import MOST_STACK, stack_need
from monk_x86_64.lower.stack import unsigned_abs


def test_the_stack_holds_the_need_the_wrapper_and_the_runtime() raises:
    """A function's need already holds its return address and saved
    `%rbp`: 16 bytes and its frame, and what its calls need."""
    assert_equal(stack_need(16, 0, 0), 5 * 4096)
    assert_equal(stack_need(32, 0, 0), 5 * 4096)
    assert_equal(stack_need(16, 0, 16), 5 * 4096)
    var big: UInt64 = 1 << 24
    assert_equal(stack_need(big + 16, 16, 0), big + 5 * 4096)
    var most = unsigned_abs(Int32.max & ~15)
    assert_equal(
        stack_need(most + 16, Int32.max & ~15, 8 << 20),
        (UInt64(1) << 32) + (8 << 20) + 4 * 4096,
    )


def test_a_stack_beyond_any_machine_is_capped() raises:
    assert_equal(stack_need(UInt64.max, 16, 0), MOST_STACK)
    assert_equal(stack_need(MOST_STACK, 0, 0), MOST_STACK)
    assert_equal(stack_need(MOST_STACK - 4096, 0, UInt64.max), MOST_STACK)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
