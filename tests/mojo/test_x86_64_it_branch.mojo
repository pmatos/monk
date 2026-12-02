"""The port of funk's crates/funk-x86-64/tests/branch.rs.

How `br` and `cond_br` are lowered (pmatos/funk#19): blocks in the order of the
body, each at its label, a jump unless the successor comes next
(`docs/decisions/x86-64-backend-lowering.md#branches`), a test of bit 0
of the condition (`docs/decisions/x86-64-backend.md#values-and-widths`),
and the values a successor passes copied into its block's arguments as
one parallel move
(`docs/decisions/x86-64-backend-lowering.md#block-arguments`).
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.ir.location import LocRef
from x86_64_common import shown
from x86_64_it_b_common import module_asm, uncompiled


def lowered(funcs: String) raises -> String:
    """The assembly of the functions `funcs`, each with its ops at `@0`."""
    return module_asm(String(funcs, "\nlocs {\n  @0 = unknown\n}\n"))


def code(lines: List[String]) -> String:
    """The instructions `lines`, each on a line of its own, and the labels,
    which end with `:`, on lines of their own."""
    var out = String()
    for l in lines:
        if l.endswith(":"):
            out += String(l, "\n")
        else:
            out += String("\t", l, "\n")
    return out^


def assert_has(asm: String, lines: List[String]) raises:
    """Asserts that `asm` holds the code of `lines`, in a row."""
    var want = code(lines)
    assert_true(want in asm, String(want, "\nnot in\n", asm))


comptime SWAP = """func @f(%a: i32, %b: i32, %c: i1) -> i32 {
^entry:
  br ^loop(%a, %b) @0
^loop(%x: i32, %y: i32):
  cond_br %c, ^loop(%y, %x), ^exit(%x) @0
^exit(%r: i32):
  ret %r @0
}
"""
"""A loop that swaps two `i32` while `%c` holds. The slots are `%a` at
`-8`, `%b` at `-16`, `%c` at `-24`, `%x` at `-32`, `%y` at `-40` and `%r`
at `-48`."""


def test_a_swap_goes_through_rcx_and_each_edge_moves_its_own_values() raises:
    assert_has(
        lowered(SWAP),
        [
            "# br ^loop(%a, %b) @0",
            "movq\t-8(%rbp), %rax",
            "movq\t%rax, -32(%rbp)",
            "movq\t-16(%rbp), %rax",
            "movq\t%rax, -40(%rbp)",
            ".Lb0_loop:",
            "# cond_br %c, ^loop(%y, %x), ^exit(%x) @0",
            "movq\t-24(%rbp), %rax",
            "testb\t$1, %al",
            "jz\t.Lc0_1",
            "movq\t-32(%rbp), %rcx",
            "movq\t-40(%rbp), %rax",
            "movq\t%rax, -32(%rbp)",
            "movq\t%rcx, -40(%rbp)",
            "jmp\t.Lb0_loop",
            ".Lc0_1:",
            "movq\t-32(%rbp), %rax",
            "movq\t%rax, -48(%rbp)",
            ".Lb0_exit:",
        ],
    )


def test_a_rotation_saves_one_slot_and_a_value_may_go_to_several_arguments() raises:
    var rotate = String(
        "func @f(%a: i8, %b: i8, %c: i8) -> i8 {\n",
        "^entry:\n",
        "  br ^loop(%a, %b, %c) @0\n",
        "^loop(%x: i8, %y: i8, %z: i8):\n",
        "  br ^loop(%y, %z, %x) @0\n",
        "}\n",
    )
    # %x at -32, %y at -40, %z at -48.
    assert_has(
        lowered(rotate),
        [
            "# br ^loop(%y, %z, %x) @0",
            "movq\t-32(%rbp), %rcx",
            "movq\t-40(%rbp), %rax",
            "movq\t%rax, -32(%rbp)",
            "movq\t-48(%rbp), %rax",
            "movq\t%rax, -40(%rbp)",
            "movq\t%rcx, -48(%rbp)",
            "jmp\t.Lb0_loop",
        ],
    )
    var fan = rotate.replace("br ^loop(%y, %z, %x)", "br ^loop(%x, %x, %x)")
    assert_has(
        lowered(fan),
        [
            "# br ^loop(%x, %x, %x) @0",
            "movq\t-32(%rbp), %rax",
            "movq\t%rax, -40(%rbp)",
            "movq\t-32(%rbp), %rax",
            "movq\t%rax, -48(%rbp)",
            "jmp\t.Lb0_loop",
        ],
    )


def cond(term: String, order: List[String]) raises -> String:
    """The code from the test of `@h(%c: i1, %a: i16)`'s `cond_br` `term` to
    the label of the block after it, with the blocks `order` after the
    entry, each returning. `%a` is at `-16`, and the blocks' arguments
    follow it in their order."""
    var text = String("func @h(%c: i1, %a: i16) {\n^entry:\n  ", term, " @0\n")
    for b in order:
        text += String("^", b, ":\n  ret @0\n")
    var asm = lowered(String(text, "}\n"))
    var found = asm.find("\ttestb")
    assert_true(Bool(found), String("a test in\n", asm))
    var start = found.value()
    var rest = String(asm[byte=start:])
    var block = rest.find("\n.Lb0_")
    assert_true(Bool(block), String("a block in\n", asm))
    return String(rest[byte = : block.value() + 1])


def test_a_cond_br_without_moves_jumps_straight_to_its_blocks() raises:
    var test = "testb\t$1, %al"
    assert_equal(
        cond("cond_br %c, ^t, ^e", ["t", "e", "o"]),
        code([test, "jz\t.Lb0_e"]),
    )
    assert_equal(
        cond("cond_br %c, ^t, ^e", ["e", "t", "o"]),
        code([test, "jnz\t.Lb0_t"]),
    )
    assert_equal(
        cond("cond_br %c, ^t, ^e", ["o", "t", "e"]),
        code([test, "jnz\t.Lb0_t", "jmp\t.Lb0_e"]),
    )


def test_a_cond_br_lays_out_its_edges_so_that_the_next_block_may_follow() raises:
    var test = "testb\t$1, %al"
    # Only ^t's edge moves: the jump goes straight to ^e.
    assert_equal(
        cond("cond_br %c, ^t(%a), ^e", ["o", "t(%x: i16)", "e"]),
        code(
            [
                test,
                "jz\t.Lb0_e",
                "movq\t-16(%rbp), %rax",
                "movq\t%rax, -24(%rbp)",
                "jmp\t.Lb0_t",
            ]
        ),
    )
    # Only ^e's edge moves, and ^e comes next.
    assert_equal(
        cond("cond_br %c, ^t, ^e(%a)", ["e(%y: i16)", "t", "o"]),
        code(
            [
                test,
                "jnz\t.Lb0_t",
                "movq\t-16(%rbp), %rax",
                "movq\t%rax, -24(%rbp)",
            ]
        ),
    )
    # Both edges move and ^t comes next: ^e's edge goes first and jumps,
    # and ^t's ends the branch.
    assert_equal(
        cond("cond_br %c, ^t(%a), ^e(%a)", ["t(%x: i16)", "e(%y: i16)", "o"]),
        code(
            [
                test,
                "jnz\t.Lc0_1",
                "movq\t-16(%rbp), %rax",
                "movq\t%rax, -32(%rbp)",
                "jmp\t.Lb0_e",
                ".Lc0_1:",
                "movq\t-16(%rbp), %rax",
                "movq\t%rax, -24(%rbp)",
            ]
        ),
    )
    # Both edges move and neither block comes next: each edge jumps.
    assert_equal(
        cond("cond_br %c, ^t(%a), ^e(%a)", ["o", "t(%x: i16)", "e(%y: i16)"]),
        code(
            [
                test,
                "jz\t.Lc0_1",
                "movq\t-16(%rbp), %rax",
                "movq\t%rax, -24(%rbp)",
                "jmp\t.Lb0_t",
                ".Lc0_1:",
                "movq\t-16(%rbp), %rax",
                "movq\t%rax, -32(%rbp)",
                "jmp\t.Lb0_e",
            ]
        ),
    )
    # Both edges move into the block that comes next: only the edge that
    # ends the branch may fall through, so the edge in the middle jumps.
    assert_equal(
        cond("cond_br %c, ^j(%a), ^j(%a)", ["j(%x: i16)", "o", "p"]),
        code(
            [
                test,
                "jnz\t.Lc0_1",
                "movq\t-16(%rbp), %rax",
                "movq\t%rax, -24(%rbp)",
                "jmp\t.Lb0_j",
                ".Lc0_1:",
                "movq\t-16(%rbp), %rax",
                "movq\t%rax, -24(%rbp)",
            ]
        ),
    )


def test_a_br_to_the_next_block_falls_through() raises:
    var text = String(
        "func @f(%a: i64) -> i64 {\n",
        "^entry:\n",
        "  br ^b @0\n",
        "^c:\n",
        "  ret %a @0\n",
        "^b:\n",
        "  br ^d @0\n",
        "^d:\n",
        "  br ^c @0\n",
        "}\n",
    )
    var asm = lowered(text)
    var cases: List[Tuple[String, String]] = [
        (String("^b"), String("\tjmp\t.Lb0_b\n.Lb0_c:\n")),
        (String("^d"), String(".Lb0_d:\n")),
        (String("^c"), String("\tjmp\t.Lb0_c\n\t.size\t")),
    ]
    for c in cases:
        var want = String("\t# br ", c[0], " @0\n", c[1])
        assert_true(want in asm, String(want, "\nnot in\n", asm))


def test_each_function_has_labels_of_its_own() raises:
    var one = String("func @f() {\n^entry:\n  br ^b @0\n^b:\n  ret @0\n}\n")
    var two = one.replace("@f", "@g")
    var asm = lowered(String(one, "\n", two))
    assert_true(".Lb0_b:\n" in asm and ".Lb1_b:\n" in asm, asm)


def test_a_block_argument_of_a_width_the_backend_lacks_is_reported_once() raises:
    var text = String(
        "func @f(%a: i8) -> i8 {\n",
        "^entry:\n",
        "  %w: i256 = zext %a @0\n",
        "  br ^b(%w, %a) @0\n",
        "^b(%x: i256, %y: i8):\n",
        "  ret %y @0\n",
        "}\n",
        "\n",
        "locs {\n",
        "  @0 = unknown\n",
        "}\n",
    )
    var ds = uncompiled(text)
    assert_equal(len(ds), 2, shown(ds))
    assert_true(ds[0].block == Optional(String("entry")), shown(ds))
    assert_true(ds[0].op == Optional(0), shown(ds))
    assert_true(ds[0].loc == Optional(LocRef(0)), shown(ds))
    assert_true(ds[1].block == Optional(String("b")), shown(ds))
    assert_true(ds[1].op == Optional[Int](None), shown(ds))
    assert_true(ds[1].loc == Optional(LocRef(0)), shown(ds))
    assert_true(ds[1].message.startswith("block argument %x: "), shown(ds))


def test_unreachable_is_ud2_and_nothing_falls_out_of_it() raises:
    """`unreachable` (pmatos/funk#228) is `ud2`, which traps: a run that reaches it is
    UB, and it stops there rather than run into the block placed after
    it."""
    var asm = lowered(
        String(
            "func @f(%c: i1, %a: i32) -> i32 {\n",
            "^entry:\n",
            "  cond_br %c, ^dead, ^ok @0\n",
            "^dead:\n",
            "  unreachable @0\n",
            "^ok:\n",
            "  ret %a @0\n",
            "}\n",
        )
    )
    assert_has(
        asm,
        ["jz\t.Lb0_ok", ".Lb0_dead:", "# unreachable @0", "ud2", ".Lb0_ok:"],
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
