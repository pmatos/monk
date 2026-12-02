"""The port of funk's `crates/funk-x86-64/tests/compare.rs`: how `icmp` and
`select` are lowered (pmatos/funk#16): `icmp` extends both operands from `N` bits as
its predicate reads them, then is one `cmpq` and one `setCC`
(`docs/decisions/x86-64-backend.md#values-and-widths`); `select` tests bit
0 of its condition and is one `cmovzq`, with no branch
(`docs/decisions/x86-64-backend-lowering.md#select`)."""

from std.testing import TestSuite, assert_false, assert_true

from monk_ir.dialects.core.compare import predicates
from monk_x86_64.width import one_register
from x86_64_it_a_common import contains, extend, one_op


def table() -> List[Tuple[String, Bool, String]]:
    """Each predicate, whether it reads its operands as unsigned (or as
    bits), and its `setCC`."""
    return [
        ("eq", True, "sete"),
        ("ne", True, "setne"),
        ("slt", False, "setl"),
        ("sle", False, "setle"),
        ("sgt", False, "setg"),
        ("sge", False, "setge"),
        ("ult", True, "setb"),
        ("ule", True, "setbe"),
        ("ugt", True, "seta"),
        ("uge", True, "setae"),
    ]


def test_icmp_extends_both_operands_then_compares_and_sets_al() raises:
    var names = List[String]()
    for p in table():
        names.append(p[0])
    assert_true(names == predicates(), "the table's predicates are the core's")
    for w in one_register():
        for p in table():
            var line = String("%r: i1 = icmp ", p[0], " %a, %b")
            var code = String(
                "\t# ",
                line,
                " @0\n\tmovq\t-8(%rbp), %rax\n",
                extend(p[1], w, False),
                "\tmovq\t-16(%rbp), %rcx\n",
                extend(p[1], w, True),
                "\tcmpq\t%rcx, %rax\n\t",
                p[2],
                "\t%al\n\tmovq\t%rax, -24(%rbp)\n\t# ret %r @0\n",
            )
            var asm = one_op(String("%a: i", w, ", %b: i", w), "i1", line)
            contains(asm, code)


def test_select_tests_bit_0_of_its_condition_and_moves_with_no_branch() raises:
    for w in one_register():
        var line = String("%r: i", w, " = select %c, %a, %b")
        var code = String(
            "\t# ",
            line,
            " @0\n\tmovq\t-8(%rbp), %rcx\n\tmovq\t-16(%rbp), %rax\n",
            (
                "\ttestb\t$1, %cl\n\tcmovzq\t-24(%rbp), %rax\n\tmovq\t%rax,"
                " -32(%rbp)\n"
            ),
            "\t# ret %r @0\n",
        )
        var params = String("%c: i1, %a: i", w, ", %b: i", w)
        var asm = one_op(params, String("i", w), line)
        contains(asm, code)
        var body = asm.copy()
        if case .Some(end) = asm.find("\t# ret"):
            body = String(asm[byte=:end])
        assert_false("\tj" in body, String("a branch in\n", asm))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
