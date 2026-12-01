"""The tests of funk's `width.rs`."""

from std.testing import TestSuite, assert_equal

from monk_ir.ir.attr import Type
from monk_x86_64.asm import Asm, Reg
from monk_x86_64.width import (
    PAIR,
    POINTER,
    Class,
    Ext,
    check,
    class_of,
    extend,
    one_register,
    words,
)


def rejected(ty: Type) raises -> String:
    """Why `check` rejects `ty`, or fails the test."""
    try:
        _ = check(ty)
    except e:
        return String(e)
    raise Error(String(ty, " is lowered"))


def test_only_the_six_widths_two_float_formats_and_pointers_are_lowered() raises:
    var ws = one_register()
    ws.append(PAIR)
    for w in ws:
        assert_equal(check(Type.word(String("i", w))), w)
    assert_equal(check(Type.word("f32")), 32)
    assert_equal(check(Type.word("f64")), 64)
    for t in [
        "i7",
        "i33",
        "i65",
        "i127",
        "i129",
        "i256",
        "i16777215",
        "f16",
        "bf16",
        "f128",
    ]:
        assert_equal(
            rejected(Type.word(t)),
            String(
                "the x86-64 backend lowers i1, i8, i16, i32, i64, i128, f32,",
                " f64 and pointers, not ",
                t,
            ),
        )
    _ = rejected(Type.word("toy.tok"))
    assert_equal(check(Type.word("ptr")), POINTER)
    assert_equal(class_of(Type.word("ptr")), Class.Int)


def test_floats_pass_in_sse_registers() raises:
    assert_equal(class_of(Type.word("f32")), Class.Sse)
    assert_equal(class_of(Type.word("f64")), Class.Sse)
    assert_equal(class_of(Type.word("bf16")), Class.Sse)
    assert_equal(class_of(Type.word("i128")), Class.Pair)
    assert_equal(class_of(Type.word("i64")), Class.Int)
    assert_equal(words(Type.word("f64")), 1)


def test_only_i128_takes_two_eightbytes() raises:
    assert_equal(words(Type.word("i128")), 2)
    for t in ["i1", "i64", "i65", "i129", "i256", "ptr"]:
        assert_equal(words(Type.word(t)), 1, t)


def lines(ext: Ext, w: UInt32) -> String:
    """The code that extends a `w`-bit value in `%rax`."""
    var a = Asm()
    extend(a, ext, w, Reg.Rax)
    return a^.finish()


def test_extension_fills_the_high_bits() raises:
    assert_equal(lines(Ext.Sign, 64), "")
    assert_equal(lines(Ext.Zero, 64), "")
    assert_equal(lines(Ext.Sign, 1), "\tshlq\t$63, %rax\n\tsarq\t$63, %rax\n")
    assert_equal(lines(Ext.Zero, 1), "\tandl\t$1, %eax\n")
    assert_equal(lines(Ext.Sign, 8), "\tmovsbq\t%al, %rax\n")
    assert_equal(lines(Ext.Zero, 16), "\tmovzwl\t%ax, %eax\n")
    assert_equal(lines(Ext.Sign, 32), "\tmovslq\t%eax, %rax\n")
    assert_equal(lines(Ext.Zero, 32), "\tmovl\t%eax, %eax\n")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
