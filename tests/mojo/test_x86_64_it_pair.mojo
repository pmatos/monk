"""How ops at `i128` are lowered (pmatos/funk#21): each value is a pair of slots, its
low half at the lower address, and each op works on a pair of registers
(`docs/decisions/x86-64-backend-lowering.md#lowering-i128`); calls pass
an `i128` in two registers or in 16 aligned bytes of the stack, and
return it in `%rdx:%rax`
(`docs/decisions/x86-64-backend-abi.md#arguments`).

The port of funk's `crates/funk-x86-64/tests/pair.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.arith import wrap_flag_sets
from common import parse_ok
from x86_64_common import compiled
from x86_64_memory_common import matches


def lowered(funcs: String) raises -> String:
    """The assembly of the functions `funcs`."""
    var text = String(funcs, "\nlocs {\n  @0 = unknown\n}\n")
    return compiled(parse_ok(text)).module


def binary(ty: String, line: String) raises -> String:
    """The assembly of `@f(%a: i128, %b: i128) -> TY` with the one op
    `line`, whose result is `%r`. `%a` is at `-16(%rbp)` and
    `-8(%rbp)`, `%b` at `-32(%rbp)` and `-24(%rbp)`, and `%r` next."""
    return lowered(
        String(
            "func @f(%a: i128, %b: i128) -> ",
            ty,
            " {\n^entry:\n  ",
            line,
            " @0\n  ret %r @0\n}\n",
        )
    )


def assert_op(asm: String, line: String, code: List[String]) raises:
    """Checks that `asm` holds the comment of `line` and then `code`, one
    instruction a line, up to the comment of `ret %r`."""
    var body = String()
    for l in code:
        body += String("\t", l, "\n")
    var want = String("\t# ", line, " @0\n", body, "\t# ret %r @0\n")
    assert_true(want in asm, String(want, "\nnot in\n", asm))


def load_a() -> List[String]:
    """The loads of `%a` at `i128`."""
    return ["movq\t-16(%rbp), %rax", "movq\t-8(%rbp), %rdx"]


def store_r() -> List[String]:
    """The stores of a result `%r` at `i128`."""
    return ["movq\t%rax, -48(%rbp)", "movq\t%rdx, -40(%rbp)"]


def with_a(middle: List[String]) -> List[String]:
    """The loads of `%a`, then `middle`, then the stores of `%r`."""
    var out = load_a()
    out += middle.copy()
    out += store_r()
    return out^


def test_add_and_sub_carry_and_borrow_into_the_high_half_whatever_their_flags() raises:
    var ops: List[List[String]] = [
        ["add", "addq", "adcq"],
        ["sub", "subq", "sbbq"],
    ]
    for o in ops:
        for flags in wrap_flag_sets():
            var words: List[String] = [o[0]]
            words += flags.copy()
            var line = String("%r: i128 = ", String(" ").join(words), " %a, %b")
            var lo = String(o[1], "\t-32(%rbp), %rax")
            var hi = String(o[2], "\t-24(%rbp), %rdx")
            assert_op(binary("i128", line), line, with_a([lo, hi]))


def test_mul_adds_the_cross_products_into_the_high_half_of_the_low_product() raises:
    for flags in wrap_flag_sets():
        var words: List[String] = ["mul"]
        words += flags.copy()
        var line = String("%r: i128 = ", String(" ").join(words), " %a, %b")
        var code: List[String] = [
            "movq\t-16(%rbp), %rax",
            "mulq\t-32(%rbp)",
            "movq\t-16(%rbp), %rcx",
            "imulq\t-24(%rbp), %rcx",
            "addq\t%rcx, %rdx",
            "movq\t-8(%rbp), %rcx",
            "imulq\t-32(%rbp), %rcx",
            "addq\t%rcx, %rdx",
        ]
        code += store_r()
        assert_op(binary("i128", line), line, code)


def test_bitwise_ops_apply_to_each_half() raises:
    var ops: List[List[String]] = [
        ["and", "andq"],
        ["or", "orq"],
        ["xor", "xorq"],
    ]
    for o in ops:
        var line = String("%r: i128 = ", o[0], " %a, %b")
        var lo = String(o[1], "\t-32(%rbp), %rax")
        var hi = String(o[1], "\t-24(%rbp), %rdx")
        assert_op(binary("i128", line), line, with_a([lo, hi]))


def assert_shift(op: String, var middle: List[String]) raises:
    """Checks that the shift `op` of `%a` by `%b` loads the amount's low
    half into `%rcx` and then runs `middle`, between the loads of `%a`
    and the stores of `%r`."""
    var code: List[String] = ["movq\t-32(%rbp), %rcx"]
    code += middle^
    var line = String("%r: i128 = ", op, " %a, %b")
    assert_op(binary("i128", line), line, with_a(code))


def test_shifts_shift_both_halves_and_move_them_at_64_or_more() raises:
    """The amount's low half is in `%rcx`; bit 6 of `%cl` moves the halves
    one place further, with no branch."""
    var tail = "testb\t$64, %cl"
    assert_shift(
        "shl",
        [
            "shldq\t%cl, %rax, %rdx",
            "shlq\t%cl, %rax",
            "xorl\t%esi, %esi",
            tail,
            "cmovneq\t%rax, %rdx",
            "cmovneq\t%rsi, %rax",
        ],
    )
    assert_shift(
        "lshr",
        [
            "shrdq\t%cl, %rdx, %rax",
            "shrq\t%cl, %rdx",
            "xorl\t%esi, %esi",
            tail,
            "cmovneq\t%rdx, %rax",
            "cmovneq\t%rsi, %rdx",
        ],
    )
    assert_shift(
        "ashr",
        [
            "shrdq\t%cl, %rdx, %rax",
            "movq\t%rdx, %rsi",
            "sarq\t$63, %rsi",
            "sarq\t%cl, %rdx",
            tail,
            "cmovneq\t%rdx, %rax",
            "cmovneq\t%rsi, %rdx",
        ],
    )


def test_icmp_reads_the_whole_subtraction() raises:
    """`eq` and `ne` test whether the halves' differences are both zero;
    the ordering predicates subtract with a borrow, swapping the operands
    for `>` and `<=`, and read only flags that the borrow chain sets."""
    var store = "movq\t%rax, -40(%rbp)"
    var equalities: List[List[String]] = [["eq", "sete"], ["ne", "setne"]]
    for e in equalities:
        var line = String("%r: i1 = icmp ", e[0], " %a, %b")
        var code = load_a()
        code += [
            "xorq\t-32(%rbp), %rax",
            "xorq\t-24(%rbp), %rdx",
            "orq\t%rdx, %rax",
            String(e[1], "\t%al"),
            store,
        ]
        assert_op(binary("i1", line), line, code)
    var a: List[String] = ["-16(%rbp)", "-8(%rbp)"]
    var b: List[String] = ["-32(%rbp)", "-24(%rbp)"]
    var orders: List[Tuple[String, Bool, String]] = [
        (String("slt"), False, String("setl")),
        (String("sge"), False, String("setge")),
        (String("sgt"), True, String("setl")),
        (String("sle"), True, String("setge")),
        (String("ult"), False, String("setb")),
        (String("uge"), False, String("setae")),
        (String("ugt"), True, String("setb")),
        (String("ule"), True, String("setae")),
    ]
    for c in orders:
        var x = a.copy()
        var y = b.copy()
        if c[1]:
            x = b.copy()
            y = a.copy()
        var line = String("%r: i1 = icmp ", c[0], " %a, %b")
        var code: List[String] = [
            String("movq\t", x[0], ", %rax"),
            String("movq\t", x[1], ", %rdx"),
            String("cmpq\t", y[0], ", %rax"),
            String("sbbq\t", y[1], ", %rdx"),
            String(c[2], "\t%al"),
            store,
        ]
        assert_op(binary("i1", line), line, code)


def test_select_moves_in_each_half_of_its_second_value() raises:
    var asm = lowered(
        String(
            "func @f(%c: i1, %a: i128, %b: i128) -> i128 {\n^entry:\n  ",
            "%r: i128 = select %c, %a, %b @0\n  ret %r @0\n}\n",
        )
    )
    var code: List[String] = [
        "movq\t-8(%rbp), %rcx",
        "movq\t-24(%rbp), %rax",
        "movq\t-16(%rbp), %rdx",
        "testb\t$1, %cl",
        "cmovzq\t-40(%rbp), %rax",
        "cmovzq\t-32(%rbp), %rdx",
        "movq\t%rax, -56(%rbp)",
        "movq\t%rdx, -48(%rbp)",
    ]
    assert_op(asm, "%r: i128 = select %c, %a, %b", code)


def assert_widened(op: String, m: Int, var middle: List[String]) raises:
    """Checks that `op` of an `i{m}` `%a` to `i128` loads `%a`, runs
    `middle` and stores both halves of `%r`."""
    var line = String("%r: i128 = ", op, " %a")
    var asm = lowered(
        String(
            "func @f(%a: i",
            m,
            ") -> i128 {\n^entry:\n  ",
            line,
            " @0\n  ret %r @0\n}\n",
        )
    )
    var code: List[String] = ["movq\t-8(%rbp), %rax"]
    code += middle^
    code += ["movq\t%rax, -24(%rbp)", "movq\t%rdx, -16(%rbp)"]
    assert_op(asm, line, code)


def test_width_changes_fill_or_drop_the_high_half() raises:
    assert_widened("zext", 8, ["movzbl\t%al, %eax", "xorl\t%edx, %edx"])
    assert_widened("zext", 64, ["xorl\t%edx, %edx"])
    assert_widened(
        "sext",
        1,
        [
            "shlq\t$63, %rax",
            "sarq\t$63, %rax",
            "movq\t%rax, %rdx",
            "sarq\t$63, %rdx",
        ],
    )
    assert_widened(
        "sext",
        32,
        ["movslq\t%eax, %rax", "movq\t%rax, %rdx", "sarq\t$63, %rdx"],
    )
    for n in [1, 8, 64]:
        var line = String("%r: i", n, " = trunc %a")
        var asm = lowered(
            String(
                "func @f(%a: i128) -> i",
                n,
                " {\n^entry:\n  ",
                line,
                " @0\n  ret %r @0\n}\n",
            )
        )
        assert_op(asm, line, ["movq\t-16(%rbp), %rax", "movq\t%rax, -24(%rbp)"])


def test_freeze_copies_both_halves_into_its_own_slots() raises:
    var line = "%r: i128 = freeze %a"
    assert_op(binary("i128", line), line, with_a([]))


def assert_constant(v: String, lo: String, hi: String) raises:
    """Checks that `const v` at `i128` stores `lo` and then `hi`."""
    var asm = lowered(
        String(
            "func @f() -> i128 {\n^entry:\n  %r: i128 = const ",
            v,
            " @0\n  ret %r @0\n}\n",
        )
    )
    assert_op(asm, String("%r: i128 = const ", v), [lo, hi])


def test_a_constant_is_its_low_and_its_high_64_bits() raises:
    assert_constant("0", "movq\t$0, -16(%rbp)", "movq\t$0, -8(%rbp)")
    assert_constant("-1", "movq\t$-1, -16(%rbp)", "movq\t$-1, -8(%rbp)")
    assert_constant(
        "18446744073709551616",
        "movq\t$0, -16(%rbp)",
        "movq\t$1, -8(%rbp)",
    )
    assert_constant(
        "-170141183460469231731687303715884105728",
        "movq\t$0, -16(%rbp)",
        "movabsq\t$-9223372036854775808, %rax\n\tmovq\t%rax, -8(%rbp)",
    )
    assert_constant(
        "9223372036854775808",
        "movabsq\t$-9223372036854775808, %rax\n\tmovq\t%rax, -16(%rbp)",
        "movq\t$0, -8(%rbp)",
    )


def test_poison_writes_zero_into_both_halves() raises:
    var line = "%r: i128 = poison"
    var asm = lowered(
        String(
            "func @f() -> i128 {\n^entry:\n  ", line, " @0\n  ret %r @0\n}\n"
        )
    )
    assert_op(asm, line, ["movq\t$0, -16(%rbp)", "movq\t$0, -8(%rbp)"])


def test_an_i128_returns_in_rdx_and_rax() raises:
    var asm = lowered("func @f(%a: i128) -> i128 {\n^entry:\n  ret %a @0\n}\n")
    var want = (
        "\t# ret %a @0\n\tmovq\t-16(%rbp), %rax\n\tmovq\t-8(%rbp), %rdx\n"
        "\tleave\n\tret\n"
    )
    assert_true(want in asm, asm)


def test_parameters_are_read_from_where_the_layout_puts_them() raises:
    """Five `i64`s leave one register, so the `i128` is read from the
    stack, and the `i64` after it from `%r9`. Past a seventh `i64`, an
    `i128` is read from 16 bytes further up, past a hole."""
    var asm = lowered(
        String(
            "func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %x: i128,",
            " %y: i64) -> i128 {\n^entry:\n  ret %x @0\n}\n",
        )
    )
    var want = String(
        (
            "\tmovq\t%r8, -40(%rbp)\n\tmovq\t16(%rbp), %rax\n\tmovq\t%rax,"
            " -56(%rbp)\n"
        ),
        (
            "\tmovq\t24(%rbp), %rax\n\tmovq\t%rax, -48(%rbp)\n\tmovq\t%r9,"
            " -64(%rbp)\n"
        ),
    )
    assert_true(want in asm, String(want, "\nnot in\n", asm))
    asm = lowered(
        String(
            "func @f(%x: i128, %y: i128, %z: i128, %s: i64, %w: i128) -> i128",
            " {\n^entry:\n  ret %w @0\n}\n",
        )
    )
    want = String(
        (
            "\tmovq\t%rdi, -16(%rbp)\n\tmovq\t%rsi, -8(%rbp)\n\tmovq\t%rdx,"
            " -32(%rbp)\n"
        ),
        (
            "\tmovq\t%rcx, -24(%rbp)\n\tmovq\t%r8, -48(%rbp)\n\tmovq\t%r9,"
            " -40(%rbp)\n"
        ),
        (
            "\tmovq\t16(%rbp), %rax\n\tmovq\t%rax, -56(%rbp)\n\tmovq\t32(%rbp),"
            " %rax\n"
        ),
        (
            "\tmovq\t%rax, -72(%rbp)\n\tmovq\t40(%rbp), %rax\n\tmovq\t%rax,"
            " -64(%rbp)\n"
        ),
    )
    assert_true(want in asm, String(want, "\nnot in\n", asm))


def test_a_call_passes_and_returns_both_halves() raises:
    """A call pushes an `i128` on the stack high half first, so that its
    low half is the lower address, and stores the result from `%rax` and
    `%rdx`."""
    var asm = lowered(
        String(
            "func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %x: i128,",
            " %y: i64) -> i128 {\n^entry:\n  ret %x @0\n}\n\n",
            "func @f(%n: i64, %x: i128) -> i128 {\n^entry:\n  %r: i128 = call",
            " @g %n, %n, %n, %n, %n, %x, %n @0\n  ret %r @0\n}\n",
        )
    )
    var lines: List[String] = [
        "\t# %r: i128 = call @g %n, %n, %n, %n, %n, %x, %n @0",
        "\tpushq\t-16(%rbp)",
        "\tpushq\t-24(%rbp)",
        "\tmovq\t-8(%rbp), %rdi",
        "\tmovq\t-8(%rbp), %rsi",
        "\tmovq\t-8(%rbp), %rdx",
        "\tmovq\t-8(%rbp), %rcx",
        "\tmovq\t-8(%rbp), %r8",
        "\tmovq\t-8(%rbp), %r9",
        "\tcall\tg",
        "\taddq\t$16, %rsp",
        "\tmovq\t%rax, -40(%rbp)",
        "\tmovq\t%rdx, -32(%rbp)",
        "",
    ]
    var want = String("\n").join(lines)
    assert_true(want in asm, String(want, "\nnot in\n", asm))


def test_a_swap_of_i128_block_arguments_moves_each_half_in_a_cycle() raises:
    """Swapping two `i128` block arguments is two cycles of eightbytes: one
    for the low halves and one for the high ones, each through `%rcx`."""
    var asm = lowered(
        String(
            "func @f(%a: i128, %b: i128, %c: i1) -> i128 {\n^entry:\n  br",
            " ^loop(%a, %b) @0\n^loop(%x: i128, %y: i128):\n  cond_br %c,",
            " ^loop(%y, %x), ^done @0\n^done:\n  ret %x @0\n}\n",
        )
    )
    var saves = matches(asm, "\tmovq\t-56(%rbp), %rcx\n") + matches(
        asm, "\tmovq\t-48(%rbp), %rcx\n"
    )
    assert_equal(saves, 2, asm)
    var halves: List[List[String]] = [["-56", "-72"], ["-48", "-64"]]
    for h in halves:
        var half = String(
            "\tmovq\t",
            h[0],
            "(%rbp), %rcx\n\tmovq\t",
            h[1],
            "(%rbp), %rax\n\tmovq\t%rax, ",
            h[0],
            "(%rbp)\n\tmovq\t%rcx, ",
            h[1],
            "(%rbp)\n",
        )
        assert_true(half in asm, String(half, "\nnot in\n", asm))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
