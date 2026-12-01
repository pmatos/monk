"""Incoming arguments through the ABI interface and function lowering: the
tests of funk's `abi/incoming_tests.rs`."""

from std.testing import TestSuite, assert_equal

from monk_x86_64.abi.abi import Arg, receive
from monk_x86_64.asm import Asm, Mem
from monk_x86_64.width import Class
from common import parse_ok
from x86_64_common import compiled


def arguments(words: List[Int]) -> List[Arg]:
    """Arguments of `words` eightbytes each, in slots from `-8(%rbp)`
    down."""
    var used = 0
    var out = List[Arg]()
    for w in words:
        used += w
        out.append(Arg(Mem(Int32(-8 * used)), Class.int(w)))
    return out^


def after(s: String, pat: String) raises -> String:
    """What follows the first `pat` in `s`."""
    var i = s.find(pat)
    if not i:
        raise Error(String(pat, " is not in ", s))
    return String(s[byte = i.value() + pat.byte_length() :])


def before(s: String, pat: String) raises -> String:
    """What comes before the first `pat` in `s`."""
    var i = s.find(pat)
    if not i:
        raise Error(String(pat, " is not in ", s))
    return String(s[byte = : i.value()])


def lowered_receipt(words: List[Int], hidden: Bool) raises -> String:
    """Characterize lowering before moving receipt behind its own interface.
    The optional result-area address follows the parameters and one
    constant."""
    var params = String()
    for i in range(len(words)):
        if i > 0:
            params += ", "
        params += String("%p", i, ": i", 128 if words[i] == 2 else 64)
    var results = "-> i64, i64, i64" if hidden else ""
    var ret = "%v, %v, %v" if hidden else ""
    var text = String(
        "func @f(",
        params,
        ") ",
        results,
        " {\n^entry:\n  %v: i64 = const 0 @0\n  ret ",
        ret,
        " @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )
    var asm = compiled(parse_ok(text)).module
    var prologue = after(asm, "\tmovq\t%rsp, %rbp\n")
    var receipt = before(prologue, ".Lb0_entry:\n")
    return after(receipt, "\n")  # The frame's subq.


def test_lowering_preserves_register_reuse_after_a_stack_pair() raises:
    var expected = String(
        "\tmovq\t%rdi, -8(%rbp)\n",
        "\tmovq\t%rsi, -16(%rbp)\n",
        "\tmovq\t%rdx, -24(%rbp)\n",
        "\tmovq\t%rcx, -32(%rbp)\n",
        "\tmovq\t%r8, -40(%rbp)\n",
        "\tmovq\t16(%rbp), %rax\n\tmovq\t%rax, -56(%rbp)\n",
        "\tmovq\t24(%rbp), %rax\n\tmovq\t%rax, -48(%rbp)\n",
        "\tmovq\t%r9, -64(%rbp)\n",
    )
    assert_equal(lowered_receipt([1, 1, 1, 1, 1, 2, 1], False), expected)


def test_lowering_receives_the_result_area_before_shifted_parameters() raises:
    var expected = String(
        "\tmovq\t%rdi, -64(%rbp)\n",
        "\tmovq\t%rsi, -8(%rbp)\n",
        "\tmovq\t%rdx, -16(%rbp)\n",
        "\tmovq\t%rcx, -24(%rbp)\n",
        "\tmovq\t%r8, -32(%rbp)\n",
        "\tmovq\t16(%rbp), %rax\n\tmovq\t%rax, -48(%rbp)\n",
        "\tmovq\t24(%rbp), %rax\n\tmovq\t%rax, -40(%rbp)\n",
    )
    # Six parameter eightbytes, the constant, then the result-area address.
    assert_equal(lowered_receipt([1, 1, 1, 1, 2], True), expected)


def received(words: List[Int], hidden: Optional[Int32]) raises -> String:
    """The code that receives arguments of `words` eightbytes each."""
    var asm = Asm()
    var slot: Optional[Mem] = None
    if hidden:
        slot = Mem(hidden.value())
    try:
        receive(asm, arguments(words), slot)
    except i:
        raise Error(String("argument ", i, " is out of reach"))
    return asm^.finish()


def test_receipt_without_parameters_only_stores_a_hidden_address_when_present() raises:
    assert_equal(received([], None), "")
    assert_equal(received([], Int32(-8)), "\tmovq\t%rdi, -8(%rbp)\n")


def test_receipt_uses_six_registers_then_the_stack_above_the_saved_frame() raises:
    assert_equal(
        received(List[Int](length=8, fill=1), None),
        String(
            "\tmovq\t%rdi, -8(%rbp)\n",
            "\tmovq\t%rsi, -16(%rbp)\n",
            "\tmovq\t%rdx, -24(%rbp)\n",
            "\tmovq\t%rcx, -32(%rbp)\n",
            "\tmovq\t%r8, -40(%rbp)\n",
            "\tmovq\t%r9, -48(%rbp)\n",
            "\tmovq\t16(%rbp), %rax\n\tmovq\t%rax, -56(%rbp)\n",
            "\tmovq\t24(%rbp), %rax\n\tmovq\t%rax, -64(%rbp)\n",
        ),
    )


def test_receipt_stores_three_register_pairs_low_half_first() raises:
    assert_equal(
        received([2, 2, 2], None),
        String(
            "\tmovq\t%rdi, -16(%rbp)\n",
            "\tmovq\t%rsi, -8(%rbp)\n",
            "\tmovq\t%rdx, -32(%rbp)\n",
            "\tmovq\t%rcx, -24(%rbp)\n",
            "\tmovq\t%r8, -48(%rbp)\n",
            "\tmovq\t%r9, -40(%rbp)\n",
        ),
    )


def test_receipt_leaves_the_last_register_for_a_scalar_after_a_spilled_pair() raises:
    assert_equal(
        received([1, 1, 1, 1, 1, 2, 1], None),
        lowered_receipt([1, 1, 1, 1, 1, 2, 1], False),
    )


def test_receipt_skips_the_stack_alignment_hole_before_a_pair() raises:
    assert_equal(
        received([2, 2, 2, 1, 2], None),
        String(
            "\tmovq\t%rdi, -16(%rbp)\n",
            "\tmovq\t%rsi, -8(%rbp)\n",
            "\tmovq\t%rdx, -32(%rbp)\n",
            "\tmovq\t%rcx, -24(%rbp)\n",
            "\tmovq\t%r8, -48(%rbp)\n",
            "\tmovq\t%r9, -40(%rbp)\n",
            "\tmovq\t16(%rbp), %rax\n\tmovq\t%rax, -56(%rbp)\n",
            "\tmovq\t32(%rbp), %rax\n\tmovq\t%rax, -72(%rbp)\n",
            "\tmovq\t40(%rbp), %rax\n\tmovq\t%rax, -64(%rbp)\n",
        ),
    )


def test_receipt_shifts_parameters_for_the_hidden_result_area_address() raises:
    assert_equal(
        received([1, 1, 1, 1, 2], Int32(-64)),
        lowered_receipt([1, 1, 1, 1, 2], True),
    )
    assert_equal(
        received([2, 2, 1, 2], Int32(-64)),
        String(
            "\tmovq\t%rdi, -64(%rbp)\n",
            "\tmovq\t%rsi, -16(%rbp)\n",
            "\tmovq\t%rdx, -8(%rbp)\n",
            "\tmovq\t%rcx, -32(%rbp)\n",
            "\tmovq\t%r8, -24(%rbp)\n",
            "\tmovq\t%r9, -40(%rbp)\n",
            "\tmovq\t16(%rbp), %rax\n\tmovq\t%rax, -56(%rbp)\n",
            "\tmovq\t24(%rbp), %rax\n\tmovq\t%rax, -48(%rbp)\n",
        ),
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
