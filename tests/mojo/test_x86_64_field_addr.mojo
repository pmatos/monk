"""The tests of funk's lower/field_addr.rs."""

from std.testing import TestSuite, assert_equal, assert_true

from x86_64_common import shown
from x86_64_memory_common import lowered, matches, unlowered


def text(items: String, func: String) -> String:
    """A module of the items and the function, whose table has @0."""
    return String(items, "\n\n", func, "\n\nlocs {\n  @0 = unknown\n}\n")


comptime ROW = (
    "aggregate @row() memory(0) size(48) align(8) field(0, i32) "
    "field(8, i24, 4) field(24, float(15, 64)) field(40, ptr) {\n}"
)


def test_a_field_adds_its_offset_and_the_first_adds_nothing() raises:
    var asm = lowered(
        text(
            ROW,
            String(
                (
                    "func @f(%p: ptr) -> ptr, ptr {\n^entry:\n  %a: ptr ="
                    " fieldaddr @row 0 %p @0\n  "
                ),
                "%b: ptr = fieldaddr @row 3 %p @0\n  ret %a, %b @0\n}",
            ),
        )
    )
    assert_true("\tleaq\t40(%rax), %rax\n" in asm, asm)
    assert_equal(matches(asm, "leaq"), 1, asm)


def test_an_element_adds_its_index_read_as_signed_times_the_rounded_stride() raises:
    var asm = lowered(
        text(
            ROW,
            String(
                "func @f(%p: ptr, %k: i1, %l: i128) -> ptr, ptr {\n^entry:\n  ",
                (
                    "%a: ptr = fieldaddr @row 1 %p, %k @0\n  %b: ptr ="
                    " fieldaddr @row 1 %p, %l @0\n  "
                ),
                "ret %a, %b @0\n}",
            ),
        )
    )
    # An i24 takes 3 bytes, rounded up to its alignment of 4.
    var scaled = (
        "\timulq\t$4, %rcx, %rcx\n\taddq\t%rcx, %rax\n\tleaq\t8(%rax), %rax\n"
    )
    assert_equal(matches(asm, scaled), 2, asm)
    assert_true("\tshlq\t$63, %rcx\n\tsarq\t$63, %rcx\n\timulq" in asm, asm)


def test_an_offset_is_added_modulo_2_64_through_rcx_past_a_displacement() raises:
    var big = String(
        "aggregate @big() memory(0) size(18446744073709551615) align(8) ",
        (
            "field(0, i8, 4) field(2147483648, i64) field(18446744073709551600,"
            " i64) {\n}"
        ),
    )
    var asm = lowered(
        text(
            big,
            String(
                "func @f(%p: ptr, %k: i64) -> ptr, ptr, ptr {\n^entry:\n  ",
                (
                    "%a: ptr = fieldaddr @big 1 %p @0\n  %b: ptr = fieldaddr"
                    " @big 2 %p @0\n  "
                ),
                "%c: ptr = fieldaddr @big 0 %p, %k @0\n  ret %a, %b, %c @0\n}",
            ),
        )
    )
    assert_true(
        "\tmovabsq\t$2147483648, %rcx\n\taddq\t%rcx, %rax\n" in asm, asm
    )
    # 2^64 - 16 is -16 modulo 2^64.
    assert_true("\tleaq\t-16(%rax), %rax\n" in asm, asm)
    # An element of one byte needs no multiplication.
    assert_true("imulq" not in asm, asm)
    var added = "\taddq\t%rcx, %rax\n\tmovq\t%rax, "
    assert_equal(matches(asm, added), 2, asm)


def test_a_layout_of_a_memory_of_wider_units_is_reported_where_its_pointers_are_defined() raises:
    var ds = unlowered(
        text(
            String(
                "layout memory(1, unit(16), pointer(32), little)\n\n",
                (
                    "aggregate @w() memory(1) size(4) align(2) field(0, i16)"
                    " field(2, i16) {\n}"
                ),
            ),
            String(
                (
                    "func @f(%p: ptr(1)) {\n^entry:\n  %a: ptr(1) = fieldaddr"
                    " @w 1 %p @0\n  "
                ),
                "ret @0\n}",
            ),
        )
    )
    var at = List[String]()
    for d in ds:
        var colon = d.message.find(":")
        at.append(
            String(d.message[byte = : colon.value()]) if colon else d.message
        )
    assert_true(at == [String("parameter %p"), String("%a")], shown(ds))
    for d in ds:
        assert_true("memory 1 of 16-bit units" in d.message, shown(ds))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
