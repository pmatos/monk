"""The tests of funk's `abi.rs`."""

from std.testing import TestSuite, assert_equal, assert_false

from monk_x86_64.abi.abi import stack_arg_offset, symbol


def test_words_are_their_own_symbols() raises:
    for name in ["seven", "add3", "acc.1", "main", "rax", "etext", "x_"]:
        assert_equal(symbol(name), name)


def test_other_names_are_spelled_in_hexadecimal() raises:
    assert_equal(symbol(""), "__funk_sym_")
    assert_equal(symbol("1"), "__funk_sym_31")
    assert_equal(symbol("a b"), "__funk_sym_612062")
    assert_equal(symbol("é"), "__funk_sym_c3a9")
    assert_equal(symbol("_ZN3foo$LT$E"), "__funk_sym_5f5a4e33666f6f244c542445")
    assert_equal(
        symbol("__funk_sym_31"), "__funk_sym_5f5f66756e6b5f73796d5f3331"
    )
    assert_equal(symbol("_end"), "__funk_sym_5f656e64")
    assert_equal(symbol("_start.v2"), "__funk_sym_5f73746172742e7632")


def test_stack_arguments_follow_the_return_address() raises:
    assert_equal(stack_arg_offset(0).value(), 16)
    assert_equal(stack_arg_offset(24).value(), 40)
    assert_equal(stack_arg_offset(UInt(Int32.max) - 16).value(), Int32.max)
    assert_false(Bool(stack_arg_offset(UInt(Int32.max) - 15)))
    assert_false(Bool(stack_arg_offset(UInt.max)))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
