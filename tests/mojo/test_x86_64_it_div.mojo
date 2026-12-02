"""The port of funk's `crates/funk-x86-64/tests/div.rs`: how `sdiv`, `udiv`,
`srem` and `urem` are lowered (pmatos/funk#18): one bare `idiv` or `div` of the op's
own size, with no guard against a zero divisor or the signed minimum
divided by `-1`, the same with `exact` as without
(`docs/decisions/x86-64-backend-lowering.md#division`)."""

from std.testing import TestSuite

from x86_64_it_a_common import contains, lowered


def lowers_to(w: UInt32, line: String, body: List[String]) raises:
    """Asserts that `line` at `iW` lowers to `body` and nothing more: `%a`
    is in `-8(%rbp)`, `%b` in `-16(%rbp)`, and the result goes to
    `-24(%rbp)`."""
    var code = String(
        "\t# ", line, " @0\n\tmovq\t-8(%rbp), %rax\n\tmovq\t-16(%rbp), %rcx\n"
    )
    for ins in body:
        code += String("\t", ins, "\n")
    code += "\t# ret %r @0\n"
    contains(lowered(w, line), code)


def store(r: String) -> String:
    """The instruction that stores `r` into the result's slot."""
    return String("movq\t", r, ", -24(%rbp)")


def entry(op: String, var body: List[String]) -> Tuple[String, List[String]]:
    """The op `op` with the instructions `body` it lowers to."""
    return (op, body^)


def test_i16_i32_and_i64_divide_rdx_rax_by_rcx_at_their_size() raises:
    var widths: List[Tuple[UInt32, String, String, String, String, String]] = [
        (UInt32(16), "cwtd", "w", "%cx", "%rax", "%rdx"),
        (UInt32(32), "cltd", "l", "%ecx", "%rax", "%rdx"),
        (UInt32(64), "cqto", "q", "%rcx", "%rax", "%rdx"),
    ]
    for t in widths:
        var w = t[0]
        var sign = t[1]
        var size = t[2]
        var cx = t[3]
        var ax = t[4]
        var dx = t[5]
        var zero = String("xorl\t%edx, %edx")
        var ops: List[Tuple[String, String, String, String]] = [
            ("sdiv", sign, "idiv", ax),
            ("sdiv exact", sign, "idiv", ax),
            ("srem", sign, "idiv", dx),
            ("udiv", zero, "div", ax),
            ("udiv exact", zero, "div", ax),
            ("urem", zero, "div", dx),
        ]
        for o in ops:
            var line = String("%r: i", w, " = ", o[0], " %a, %b")
            var div = String(o[2], size, "\t", cx)
            lowers_to(w, line, [o[1], div, store(o[3])])


def test_i8_divides_ax_by_cl_with_the_remainder_in_ah() raises:
    var st = store("%rax")
    var ah = String("movb\t%ah, %al")
    var zero = String("movzbl\t%al, %eax")
    var ops = List[Tuple[String, List[String]]]()
    ops.append(entry("sdiv", ["cbtw", "idivb\t%cl", st]))
    ops.append(entry("sdiv exact", ["cbtw", "idivb\t%cl", st]))
    ops.append(entry("srem", ["cbtw", "idivb\t%cl", ah, st]))
    ops.append(entry("udiv", [zero, "divb\t%cl", st]))
    ops.append(entry("udiv exact", [zero, "divb\t%cl", st]))
    ops.append(entry("urem", [zero, "divb\t%cl", ah, st]))
    for o in ops:
        lowers_to(8, String("%r: i8 = ", o[0], " %a, %b"), o[1])


def test_i1_extends_both_operands_and_divides_as_i8() raises:
    var st = store("%rax")
    var ah = String("movb\t%ah, %al")
    var sign: List[String] = [
        "shlq\t$63, %rax",
        "sarq\t$63, %rax",
        "shlq\t$63, %rcx",
        "sarq\t$63, %rcx",
        "cbtw",
        "idivb\t%cl",
    ]
    var zero: List[String] = [
        "andl\t$1, %eax",
        "andl\t$1, %ecx",
        "movzbl\t%al, %eax",
        "divb\t%cl",
    ]
    var ops: List[Tuple[String, Bool, Bool]] = [
        ("sdiv", True, False),
        ("sdiv exact", True, False),
        ("srem", True, True),
        ("udiv", False, False),
        ("udiv exact", False, False),
        ("urem", False, True),
    ]
    for o in ops:
        var body = sign.copy() if o[1] else zero.copy()
        if o[2]:
            body.append(ah)
        body.append(st)
        lowers_to(1, String("%r: i1 = ", o[0], " %a, %b"), body)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
