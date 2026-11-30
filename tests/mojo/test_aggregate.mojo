"""Aggregates' layouts (ADR-2026-11-16-1546), on the texts of
`lean/KoanTest/Aggregate.lean`, so the two parsers reject each malformed
layout at the same place and the two validators give the same problems:
the text reads back and prints as itself, an attribute that does not
decode is a parse error at the attribute, and validation checks the
layout's memory, alignment, types and fields, in memory 0 and in a
memory of 16-bit units. The port of funk's
`crates/funk-ir/tests/aggregate.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Type
from monk_ir.ir.module import Item
from common import one_func, parse_ok
from koan_checks import assert_messages, messages, rejected_at, round_trips


def agg(attrs: String) -> String:
    """The module of `aggregate @s() attrs`."""
    return one_func(String("aggregate @s() ", attrs, " {\n}\n"))


def agg_in(layout: String, attrs: String) -> String:
    """The module of `aggregate @s() attrs` with the data layout
    `layout`."""
    return String("layout ", layout, "\n\n", agg(attrs))


comptime PAIR = "memory(0) size(16) align(8) field(0, i64) field(8, ptr)"
comptime MEM16 = "memory(1, unit(16), pointer(32), little)"


def field_at(o: UInt64, s: String) -> String:
    """The message `s` about the field at offset `o`."""
    return String("the field at offset ", o, " ", s)


def test_layouts_read_back_as_written() raises:
    round_trips(agg(PAIR))
    round_trips(agg("memory(0) size(16) align(4) field(0, i24, 4)"))
    round_trips(agg("memory(0) size(0) align(1)"))
    round_trips(
        agg("memory(0) size(4) align(4) field(0, i32) field(4, i32, 0)")
    )
    round_trips(agg("memory(0) size(18446744073709551615) align(1)"))
    round_trips(
        agg_in(
            MEM16, "memory(1) size(4) align(2) field(0, ptr(1)) field(2, i16)"
        )
    )
    round_trips(
        String(
            (
                'aggregate @"a b"() memory(0) size(1) align(1) field(0, i8)'
                " {\n}\n\n"
            ),
            one_func("func @f() {\n^e:\n  ret @0\n}\n"),
        )
    )
    round_trips(
        one_func(
            String("module @dev() {\n  aggregate @s() ", PAIR, " {\n  }\n\n}\n")
        )
    )
    var m = parse_ok(agg(PAIR))
    var want = (
        Aggregate("s", 0, 16, 8)
        .field(0, Type.word("i64"), None)
        .field(8, Type.word("ptr"), None)
    )
    assert_equal(len(m.items), 1)
    assert_true(m.items[0] == Item.aggregate(want^))


def test_attributes_that_do_not_decode_fail_where_the_spec_says() raises:
    rejected_at(
        agg("size(16) memory(0) align(8)"), 16, "writes memory(N) first"
    )
    rejected_at(agg("memory(0) size(-1) align(8)"), 26, "writes size(S) second")
    rejected_at(
        agg("memory(0) size(18446744073709551616) align(1)"), 26, "size(S)"
    )
    rejected_at(agg("memory(0) size(16) align(a)"), 35, "writes align(A) third")
    rejected_at(
        agg("memory(0) size(16)"), 1, "writes memory(N), size(S) and align(A)"
    )
    var fields: List[String] = [
        "field(0)",
        "field(0, 5)",
        "field(0, i8, 1, 2)",
        "field(0, i0x)",
        "field(-1, i8)",
        "fields(0, i8)",
    ]
    for field in fields:
        rejected_at(
            agg(String("memory(0) size(16) align(8) ", field)),
            44,
            "not a field",
        )
    # The first field that does not decode is reported, its type included,
    # before a later field that is not a field at all.
    rejected_at(
        agg("memory(0) size(16) align(8) field(0, i16777216) field(-1, i8)"),
        44,
        "not a field",
    )
    rejected_at(
        one_func("aggregate @s(%x: i8) memory(0) size(1) align(1) {\n}\n"),
        14,
        "an aggregate has no parameters",
    )
    rejected_at(
        one_func("aggregate @s() -> i8 memory(0) size(1) align(1) {\n}\n"),
        19,
        "an aggregate has no results",
    )
    rejected_at(
        one_func(
            "aggregate @s() memory(0) size(1) align(1) {\n^e:\n  ret @0\n}\n"
        ),
        1,
        "an aggregate has an empty body",
    )


def test_validation_places_each_field() raises:
    assert_messages(messages(agg(PAIR)), [])
    assert_messages(messages(agg("memory(0) size(0) align(1)")), [])
    # Four `i24` take 16 units of memory 0, each rounded up to 4.
    assert_messages(
        messages(agg("memory(0) size(16) align(4) field(0, i24, 4)")), []
    )
    assert_messages(
        messages(agg("memory(0) size(12) align(4) field(0, i24, 4)")),
        [field_at(0, "ends past the layout's size, 12")],
    )
    assert_messages(
        messages(
            agg("memory(0) size(16) align(4) field(0, i24, 4) field(12, i8)")
        ),
        ["two fields of the layout share a unit"],
    )
    assert_messages(
        messages(
            agg("memory(0) size(4) align(4) field(0, i32) field(4, i32, 0)")
        ),
        [],
    )
    assert_messages(
        messages(
            agg("memory(0) size(4) align(4) field(0, i32) field(0, i32, 0)")
        ),
        [],
    )
    assert_messages(
        messages(
            agg("memory(0) size(16) align(8) field(0, i64) field(4, i32)")
        ),
        ["two fields of the layout share a unit"],
    )
    assert_messages(
        messages(agg("memory(0) size(16) align(8) field(4, i64)")),
        [field_at(4, "is not a multiple of its type's alignment, 8")],
    )
    assert_messages(
        messages(agg("memory(0) size(8) align(8) field(4, i64)")),
        [
            field_at(4, "is not a multiple of its type's alignment, 8"),
            field_at(4, "ends past the layout's size, 8"),
        ],
    )
    assert_messages(
        messages(agg("memory(0) size(16) align(4) field(0, i64)")),
        [
            field_at(
                0, "has a type aligned to 8 units, more than the layout's 4"
            )
        ],
    )
    var aligns: List[Int] = [6, 0]
    for a in aligns:
        assert_messages(
            messages(agg(String("memory(0) size(12) align(", a, ")"))),
            [
                String(
                    "the layout is aligned to ",
                    a,
                    (
                        " units: an alignment is a power of two no larger than"
                        " 16777215"
                    ),
                )
            ],
        )


def test_validation_checks_the_memories_and_types() raises:
    assert_messages(
        messages(agg("memory(1) size(4) align(4) field(0, i32)")),
        [
            "the layout describes memory 1, which the data layout does not"
            " declare"
        ],
    )
    assert_messages(
        messages(agg("memory(0) size(8) align(8) field(0, ptr(1))")),
        ["a type names memory 1, which the data layout does not declare"],
    )
    assert_messages(
        messages(agg("memory(0) size(4) align(4) field(0, i0)")),
        ["a type of the layout is not valid"],
    )
    # A float takes the units of its bits, at the natural alignment of its
    # size, as `alloca` places it.
    assert_messages(
        messages(
            agg(
                "memory(0) size(16) align(8) field(0, f32) field(4, f16, 2)"
                " field(8, f64)"
            )
        ),
        [],
    )
    assert_messages(
        messages(agg("memory(0) size(8) align(4) field(2, f32)")),
        [field_at(2, "is not a multiple of its type's alignment, 4")],
    )
    assert_messages(
        messages(
            one_func(
                String(
                    "aggregate @f() ",
                    PAIR,
                    " {\n}\n\nfunc @f() {\n^e:\n  ret @0\n}\n",
                )
            )
        ),
        ["the symbol @f names more than one item"],
    )
    var nested = (
        "module @dev() {\n  aggregate @s() memory(1) size(4) align(4) {\n "
        " }\n\n}\n"
    )
    assert_messages(
        messages(one_func(nested)),
        [
            "the layout describes memory 1, which the data layout does not"
            " declare"
        ],
    )


def test_a_memory_of_16_bit_units_counts_its_own_units() raises:
    var oks: List[String] = [
        "memory(1) size(4) align(2) field(0, ptr(1)) field(2, i16)",
        "memory(1) size(8) align(4) field(0, ptr, 2)",
        "memory(1) size(6) align(2) field(0, i24, 2)",
    ]
    for attrs in oks:
        assert_messages(messages(agg_in(MEM16, attrs)), [])
    assert_messages(
        messages(agg_in(MEM16, "memory(1) size(6) align(4) field(2, ptr)")),
        [field_at(2, "is not a multiple of its type's alignment, 4")],
    )
    assert_messages(
        messages(agg_in(MEM16, "memory(1) size(3) align(2) field(0, i24, 2)")),
        [field_at(0, "ends past the layout's size, 3")],
    )
    assert_messages(
        messages(
            agg_in(
                "memory(1, unit(16), pointer(32), little, align(4))",
                "memory(1) size(4) align(2) field(0, ptr(1))",
            )
        ),
        [
            field_at(
                0, "has a type aligned to 4 units, more than the layout's 2"
            )
        ],
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
