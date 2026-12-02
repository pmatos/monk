"""The port of funk's `crates/funk-x86-64/tests/bitwise.rs`: how the bitwise
ops and shifts are lowered (pmatos/funk#15): `and`, `or` and `xor` are one 64-bit
instruction at every width; a shift zero-extends its amount, extends the
value of a right shift as the shift reads it, and is one 64-bit shift by
`%cl` (`docs/decisions/x86-64-backend.md#values-and-widths`,
ADR-2026-10-30-2248)."""

from std.testing import TestSuite, assert_false, assert_true

from monk_x86_64.width import one_register
from x86_64_it_a_common import assembly, contains, extend, lowered


def test_each_bitwise_op_is_one_instruction_at_every_width() raises:
    var ops: List[Tuple[String, String]] = [
        ("and", "andq"),
        ("or", "orq"),
        ("xor", "xorq"),
    ]
    for w in one_register():
        for pair in ops:
            var line = String("%r: i", w, " = ", pair[0], " %a, %b")
            var code = String(
                "\t# ",
                line,
                " @0\n\tmovq\t-8(%rbp), %rax\n\t",
                pair[1],
                "\t-16(%rbp), %rax\n\tmovq\t%rax, -24(%rbp)\n\t# ret %r @0\n",
            )
            contains(lowered(w, line), code)


def test_each_shift_extends_what_it_reads_and_shifts_by_cl() raises:
    # The op, the extension of its value (zero or sign), if any, and its
    # instruction.
    var shifts: List[Tuple[String, Optional[Bool], String]] = [
        ("shl", Optional[Bool](None), "shlq"),
        ("lshr", Optional[Bool](True), "shrq"),
        ("ashr", Optional[Bool](False), "sarq"),
    ]
    for w in one_register():
        for shift in shifts:
            var line = String("%r: i", w, " = ", shift[0], " %a, %b")
            var value = String()
            if case .Some(zero) = shift[1]:
                value = extend(zero, w, False)
            var amount = extend(True, w, True)
            var code = String(
                "\t# ",
                line,
                " @0\n\tmovq\t-8(%rbp), %rax\n",
                value,
                "\tmovq\t-16(%rbp), %rcx\n",
                amount,
                "\t",
                shift[2],
                "\t%cl, %rax\n\tmovq\t%rax, -24(%rbp)\n\t# ret %r @0\n",
            )
            contains(lowered(w, line), code)


def test_a_shift_by_a_constant_n_or_more_is_lowered_as_any_other() raises:
    # It gives poison, which any value refines: no code tests the amount.
    for w in one_register():
        var n = String("true") if w == 1 else String(w)
        for op in ["shl", "lshr", "ashr"]:
            var text = String(
                "func @f(%a: i",
                w,
                ") -> i",
                w,
                " {\n^entry:\n  %n: i",
                w,
                " = const ",
                n,
                " @0\n  %r: i",
                w,
                " = ",
                op,
                " %a, %n @0\n  ret %r @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
            )
            var asm = assembly(text)
            var at = String(op, " at i", w, ":\n", asm)
            assert_true("%cl, %rax" in asm, at)
            assert_false("cmp" in asm, at)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
