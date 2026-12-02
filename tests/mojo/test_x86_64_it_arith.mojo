"""The port of funk's `crates/funk-x86-64/tests/arith.rs`: how `add`,
`sub`, `mul` and `freeze` are lowered (pmatos/funk#14): one 64-bit instruction at
every width, the same with any flags, and `freeze` as a copy into its own
slot (`docs/decisions/x86-64-backend.md#values-and-widths`,
ADR-2026-10-30-2248); and `poison` (pmatos/funk#122), as zero in its slot
(`docs/decisions/x86-64-backend.md#poison`)."""

from std.testing import TestSuite

from monk_ir.dialects.core.arith import wrap_flag_sets
from monk_x86_64.width import one_register
from x86_64_it_a_common import contains, lowered


def test_each_op_is_one_instruction_whatever_its_flags_and_width() raises:
    var ops: List[Tuple[String, String]] = [
        ("add", "addq"),
        ("sub", "subq"),
        ("mul", "imulq"),
    ]
    for w in one_register():
        for pair in ops:
            for flags in wrap_flag_sets():
                var words = pair[0]
                for flag in flags:
                    words += String(" ", flag)
                var line = String("%r: i", w, " = ", words, " %a, %b")
                var code = String(
                    "\t# ",
                    line,
                    " @0\n\tmovq\t-8(%rbp), %rax\n\t",
                    pair[1],
                    (
                        "\t-16(%rbp), %rax\n\tmovq\t%rax, -24(%rbp)\n\t# ret %r"
                        " @0\n"
                    ),
                )
                contains(lowered(w, line), code)


def test_freeze_copies_its_operand_into_its_own_slot() raises:
    for w in one_register():
        var line = String("%r: i", w, " = freeze %b")
        var code = String(
            "\t# ",
            line,
            (
                " @0\n\tmovq\t-16(%rbp), %rax\n\tmovq\t%rax, -24(%rbp)\n\t# ret"
                " %r @0\n"
            ),
        )
        contains(lowered(w, line), code)


def test_poison_writes_zero_into_its_slot() raises:
    for w in one_register():
        var line = String("%r: i", w, " = poison")
        var code = String(
            "\t# ", line, " @0\n\tmovq\t$0, -24(%rbp)\n\t# ret %r @0\n"
        )
        contains(lowered(w, line), code)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
