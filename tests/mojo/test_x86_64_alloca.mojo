"""The tests of funk's lower/alloca.rs."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_x86_64.lower import module as lower
from monk_x86_64.lower.looping import looping
from monk_x86_64.lower.stack import Need
from common import parse_ok
from x86_64_common import all_funcs, shown
from x86_64_memory_common import matches


def module(funcs: String) raises -> Tuple[String, List[Need]]:
    """The assembly and the stack needs of a module of funcs, whose table
    has @0."""
    return module_of(String(funcs, "\n\nlocs {\n  @0 = unknown\n}\n"))


def module_of(text: String) raises -> Tuple[String, List[Need]]:
    """The assembly and the stack needs of the module that text writes."""
    var m = parse_ok(text)
    try:
        var l = lower.module(m)
        return (l.text.copy(), l.needs.copy())
    except ds:
        raise Error(String("lowering failed:\n", shown(ds)))


def test_only_blocks_on_a_cycle_loop() raises:
    var text = String(
        (
            "func @f(%n: i1) {\n^entry:\n  %p: ptr = alloca stack i8 @0\n  br"
            " ^head @0\n"
        ),
        "^head:\n  cond_br %n, ^body, ^exit @0\n^body:\n  br ^head @0\n",
        "^exit:\n  ret @0\n}\n\nfunc @g() {\n^entry:\n  ret @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )
    var fs = all_funcs(text)
    var got = List[String]()
    for l in looping(fs[0]):
        got.append(l)
    sort(got)
    assert_true(got == [String("body"), String("head")])
    assert_equal(len(looping(fs[1])), 0)


def test_an_allocation_moves_rsp_by_its_rounded_bytes_and_alignment() raises:
    var r = module(
        String(
            (
                "func @f() -> ptr {\n^entry:\n  %p: ptr = alloca stack i32 3"
                " @0\n  "
            ),
            "%q: ptr = alloca stack i8 align(64) @0\n  ret %q @0\n}",
        )
    )
    var asm = r[0]
    var needs = r[1].copy()
    assert_true("\tmovabsq\t$16, %rcx\n" in asm, asm)
    assert_true("\tandq\t$-16, %rax\n" in asm, asm)
    assert_true("\tandq\t$-64, %rax\n" in asm, asm)
    assert_true(
        "\tmovq\t%rax, %rsp\n\torq\t$0, (%rsp)\n\tmovq\t%rax, -8(%rbp)\n"
        in asm,
        asm,
    )
    # Two slots, 16 + 16 for the frame's return address and %rbp, 16 for
    # the first, and 16 + 48 of padding for the second.
    assert_equal(needs[0].bytes, 16 + 16 + 16 + 16 + 48)
    assert_false(needs[0].unbounded)


def test_an_allocation_in_a_loop_makes_the_function_unbounded() raises:
    var r = module(
        String(
            "func @f(%n: i1) {\n^entry:\n  br ^body @0\n^body:\n  ",
            "%p: ptr = alloca stack i64 @0\n  cond_br %n, ^body, ^exit @0\n",
            (
                "^exit:\n  ret @0\n}\n\nfunc @g(%n: i1) {\n^entry:\n  call @f"
                " %n @0\n  ret @0\n}"
            ),
        )
    )
    var needs = r[1].copy()
    assert_true(
        needs[0].unbounded and needs[1].unbounded, String(needs[0], needs[1])
    )


def test_a_pointer_takes_the_pointer_bytes_and_alignment_of_its_memory() raises:
    var text = String(
        "layout memory(1, unit(8), pointer(64), little, align(32))\n\n",
        (
            "func @f() -> ptr(1) {\n^entry:\n  %p: ptr(1) = alloca stack ptr(1)"
            " @0\n  "
        ),
        "ret %p @0\n}\n\nfunc @g() -> ptr {\n^entry:\n  ",
        "%p: ptr = alloca stack ptr(1) 3 @0\n  ret %p @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )
    var r = module_of(text)
    assert_true("\tandq\t$-32, %rax\n" in r[0], r[0])
    # 24 bytes round to 32, at the natural alignment 8, raised to 16.
    assert_true("\tmovabsq\t$32, %rcx\n" in r[0], r[0])
    assert_equal(r[1][0].bytes, 16 + 16 + 16 + 16)
    assert_equal(r[1][1].bytes, 16 + 16 + 32)


def test_a_float_takes_the_bytes_and_alignment_of_the_integer_of_its_width() raises:
    var r = module(
        String(
            (
                "func @f() -> ptr {\n^entry:\n  %p: ptr = alloca stack f64 3"
                " @0\n  "
            ),
            (
                "%q: ptr = alloca stack float(2, 1) @0\n  %r: ptr = alloca"
                " stack f128 @0\n  "
            ),
            "ret %q @0\n}",
        )
    )
    var asm = r[0]
    # 24 bytes round to 32; one byte and 16 bytes to 16 each.
    assert_true("\tmovabsq\t$32, %rcx\n" in asm, asm)
    assert_equal(matches(asm, "\tmovabsq\t$16, %rcx\n"), 2, asm)
    assert_equal(r[1][0].bytes, 16 + 16 + 16 + 32 + 16 + 16)


def test_a_count_past_64_bits_saturates() raises:
    var r = module(
        String(
            "func @f() -> ptr {\n^entry:\n  ",
            (
                "%p: ptr = alloca stack i64 36893488147419103232 @0\n  ret %p"
                " @0\n}"
            ),
        )
    )
    assert_true("\tmovabsq\t$-16, %rcx\n" in r[0], r[0])
    assert_equal(r[1][0].bytes, UInt64.max)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
