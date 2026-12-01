"""The tests of funk's `lower/ptr_int.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.lower import module as lower
from common import parse_ok
from x86_64_common import shown


def lowered(text: String) raises -> String:
    """The assembly that lowering the core text `text` gives, or raises
    its diagnostics, one per line."""
    var m = parse_ok(String(text, "\n\nlocs {\n  @0 = unknown\n}\n"))
    try:
        return lower.module(m).text
    except ds:
        raise Error(shown(ds))


def lowered_err(text: String) raises -> List[Diagnostic]:
    """The diagnostics that lowering the core text `text` gives, or fails
    the test if it lowers."""
    var m = parse_ok(String(text, "\n\nlocs {\n  @0 = unknown\n}\n"))
    try:
        _ = lower.module(m)
    except ds:
        return ds^
    raise Error("lowered a text that it must reject")


def test_each_op_copies_its_operand_s_slot_to_its_result_s() raises:
    var asm = lowered(
        "func @f(%x: i32) -> i32, i64 {\n^entry:\n  %p: ptr = alloca stack"
        " i32 @0\n  store nonatomic %x, %p @0\n  %a: i64 = ptr_expose %p"
        " @0\n  %q: ptr = ptr_from_int %a @0\n  %v: i32 = load nonatomic %q"
        " @0\n  ret %v, %a @0\n}"
    )
    var lines = asm.splitlines()
    for op in ["%a: i64 = ptr_expose %p @0", "%q: ptr = ptr_from_int %a @0"]:
        var at = -1
        for i in range(len(lines)):
            if op in lines[i]:
                at = i
                break
        assert_true(at >= 0, String(op, "\n", asm))
        assert_true(at + 2 < len(lines), asm)
        var first = String(lines[at + 1])
        var second = String(lines[at + 2])
        assert_true(
            first.startswith("\tmovq\t") and first.endswith(", %rax"), asm
        )
        assert_true(second.startswith("\tmovq\t%rax, "), asm)


def test_a_pointer_of_a_memory_of_32_bit_pointers_is_reported_where_it_is_defined() raises:
    var ds = lowered_err(
        "layout memory(1, unit(8), pointer(32), little)\n\nfunc @f(%p:"
        " ptr(1)) -> i32 {\n^entry:\n  %a: i32 = ptr_expose %p @0\n  %q:"
        " ptr(1) = ptr_from_int %a @0\n  %b: i32 = ptr_expose %q @0\n  ret"
        " %b @0\n}"
    )
    assert_equal(len(ds), 2, shown(ds))
    for d in ds:
        assert_true(
            "memory 1 of 8-bit units and 32-bit" in d.message, shown(ds)
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
