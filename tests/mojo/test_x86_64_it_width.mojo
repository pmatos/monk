"""The port of funk's `crates/funk-x86-64/tests/width.rs`: how `zext`,
`sext` and `trunc` are lowered (pmatos/funk#17): `zext` and `sext` extend their
operand from its width to 64 bits, by zero or by sign, and `trunc` is a
copy (`docs/decisions/x86-64-backend.md#values-and-widths`)."""

from std.testing import TestSuite

from monk_x86_64.width import one_register
from x86_64_it_a_common import contains, one_op


def lowered(m: UInt32, n: UInt32, line: String) raises -> String:
    """The assembly of `@f(%a: iM) -> iN` with the one op `line`, whose
    result is `%r`."""
    return one_op(String("%a: i", m), String("i", n), line)


def extension(sign: Bool, m: UInt32) raises -> String:
    """The instructions that extend `%rax` from `M` bits to 64, by zero or
    by sign."""
    match (sign, m):
        case (False, 1):
            return "\tandl\t$1, %eax\n"
        case (False, 8):
            return "\tmovzbl\t%al, %eax\n"
        case (False, 16):
            return "\tmovzwl\t%ax, %eax\n"
        case (False, 32):
            return "\tmovl\t%eax, %eax\n"
        case (True, 1):
            return "\tshlq\t$63, %rax\n\tsarq\t$63, %rax\n"
        case (True, 8):
            return "\tmovsbq\t%al, %rax\n"
        case (True, 16):
            return "\tmovswq\t%ax, %rax\n"
        case (True, 32):
            return "\tmovslq\t%eax, %rax\n"
        case _:
            raise Error(String("no extension from i", m))


def test_zext_and_sext_extend_their_operand_from_its_width() raises:
    var ops: List[Tuple[String, Bool]] = [("zext", False), ("sext", True)]
    for m in one_register():
        for n in one_register():
            if not m < n:
                continue
            for op in ops:
                var line = String("%r: i", n, " = ", op[0], " %a")
                var code = String(
                    "\t# ",
                    line,
                    " @0\n\tmovq\t-8(%rbp), %rax\n",
                    extension(op[1], m),
                    "\tmovq\t%rax, -16(%rbp)\n\t# ret %r @0\n",
                )
                contains(lowered(m, n, line), code)


def test_trunc_copies_its_operand_into_its_own_slot() raises:
    for m in one_register():
        for n in one_register():
            if not n < m:
                continue
            var line = String("%r: i", n, " = trunc %a")
            var code = String(
                "\t# ",
                line,
                (
                    " @0\n\tmovq\t-8(%rbp), %rax\n\tmovq\t%rax, -16(%rbp)\n\t#"
                    " ret %r @0\n"
                ),
            )
            contains(lowered(m, n, line), code)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
