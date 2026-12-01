"""The tests of funk's `asm.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_x86_64.asm import Asm, Mem, Reg


def test_registers_are_named_at_each_size() raises:
    assert_equal(Reg.Rax.at(8), "%al")
    assert_equal(Reg.Rdi.at(16), "%di")
    assert_equal(Reg.R9.at(32), "%r9d")
    assert_equal(Reg.Rsi.q(), "%rsi")
    assert_equal(String(Mem(-16)), "-16(%rbp)")
    assert_equal(Mem(-16).high(), Mem(-8))


def test_lines_are_written_in_order() raises:
    var a = Asm()
    a.label("f")
    a.ins("movq", String(Reg.Rdi.q(), ", ", Mem(-8)))
    a.ins0("ret")
    assert_equal(a^.finish(), "f:\n\tmovq\t%rdi, -8(%rbp)\n\tret\n")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
