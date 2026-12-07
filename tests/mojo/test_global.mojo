"""Globals (ADR-2026-11-09-1546, ADR-2026-11-19-0124), on the texts of
`lean/KoanTest/Global.lean`, so the two parsers reject each malformed
global at the same place and the two validators give the same problems:
the text reads back and prints as itself, an attribute that does not
decode is a parse error at the attribute, and validation checks the
global's memory, alignment, units, addresses and size, in memory 0 and
in a memory of 16-bit units. The port of funk's
`crates/funk-ir/tests/global.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.ir.globals import EXPORTED, AddrPiece, Global, InitPiece
from monk_ir.ir.int import Integer
from monk_ir.ir.module import Item
from common import one_func, parse_ok
from koan_checks import assert_messages, messages, rejected_at, round_trips


def glob(attrs: String) -> String:
    """The module of `global @g() attrs`."""
    return one_func(String("global @g() ", attrs, " {\n}\n"))


def glob_in(layout: String, attrs: String) -> String:
    """The module of `global @g() attrs` with the data layout `layout`."""
    return String("layout ", layout, "\n\n", glob(attrs))


def globs(a: String, g: String) -> String:
    """The module of `global @a() a` and `global @g() g`."""
    return one_func(
        String("global @a() ", a, " {\n}\n\nglobal @g() ", g, " {\n}\n")
    )


comptime MEM16 = "memory(1, unit(16), pointer(32), little)"


def size_over(units: UInt64, size: UInt64) -> String:
    """The message about an initializer of `units` units in a global of
    `size`."""
    return String(
        "the initializer takes ",
        units,
        " units, more than the global's size, ",
        size,
    )


def test_globals_read_back_as_written() raises:
    round_trips(glob("size(8) align(1) const units(104, 105, 0)"))
    round_trips(glob("size(0) align(1)"))
    round_trips(glob("size(4) align(4) const export units(1, 0, 0, 0)"))
    round_trips(glob("size(16) align(8) export zeros(8) addr(@g)"))
    round_trips(
        globs(
            "size(4) align(4) units(7) zeros(3)",
            "size(16) align(8) addr(@a) addr(@a, 2)",
        )
    )
    round_trips(
        glob_in(MEM16, "memory(1) size(4) align(2) units(65535) addr(@g, 1)")
    )
    round_trips(
        glob("size(1) align(1) units(340282366920938463463374607431768211456)")
    )
    round_trips(glob("size(18446744073709551615) align(1)"))
    round_trips(
        String(
            'global @"a b"() size(8) align(8) addr(@"a b") {\n}\n\n',
            one_func("func @f() {\n^e:\n  ret @0\n}\n"),
        )
    )
    round_trips(
        one_func(
            "module @dev() {\n  global @g() size(1) align(1) units(1) {\n "
            " }\n\n}\n"
        )
    )
    var m = parse_ok(glob("size(2) align(2)"))
    var want = Global("g", 0, 2, 2)
    assert_equal(len(m.items), 1)
    assert_true(m.items[0] == Item.global_(want.copy()))
    m = parse_ok(glob("size(4) align(4) const export units(1) addr(@g, 2)"))
    want = Global("g", 0, 4, 4)
    want.constant = True
    want.linkage = EXPORTED
    want.init = [
        InitPiece.units([Integer.from_i128(1)]),
        InitPiece.addr(AddrPiece("g", 2)),
    ]
    assert_equal(len(m.items), 1)
    assert_true(m.items[0] == Item.global_(want^))


def test_a_global_sits_beside_the_core_words_it_shares() raises:
    """The global's words are the core's too (#49 Q4): a global sits beside
    `alloca`'s kind `global` and the op `const` in one module, and each
    reads back as itself (`beside` in `lean/KoanTest/Global.lean`)."""
    var text = one_func(
        "global @g() size(4) align(4) const units(1, 0, 0, 0) {\n}\n\n"
        "func @f() -> i32 {\n^e:\n  %p: ptr = alloca global i32 @0\n"
        "  %c: i32 = const 1 @0\n  ret %c @0\n}\n"
    )
    round_trips(text)
    var m = parse_ok(text)
    var want = Global("g", 0, 4, 4)
    want.constant = True
    want.init = [
        InitPiece.units(
            [
                Integer.from_i128(1),
                Integer.from_i128(0),
                Integer.from_i128(0),
                Integer.from_i128(0),
            ]
        )
    ]
    assert_true(len(m.items) > 0 and m.items[0] == Item.global_(want^))
    assert_messages(
        messages(text),
        [
            "alloca allocates on the stack in M1, not as global: global and"
            " heap are hooks"
        ],
    )
    # With `alloca stack`, the module is valid.
    var valid = text.replace("alloca global", "alloca stack")
    round_trips(valid)
    assert_messages(messages(valid), [])


def test_attributes_that_do_not_decode_fail_where_the_spec_says() raises:
    rejected_at(
        glob("memory(0) size(1) align(1)"), 13, "writes memory(N) first"
    )
    rejected_at(
        glob("memory(-1) size(1) align(1)"), 13, "writes memory(N) first"
    )
    rejected_at(glob("align(1) size(1)"), 13, "writes size(S)")
    rejected_at(glob("size(-1) align(1)"), 13, "writes size(S)")
    rejected_at(glob("size(1) align(a)"), 21, "writes align(A)")
    rejected_at(
        glob("memory(1) size(1) align(18446744073709551616)"),
        31,
        "writes align(A)",
    )
    rejected_at(glob("size(1)"), 1, "writes size(S) and align(A)")
    rejected_at(glob("size(1) align(1) export const"), 37, "not a piece")
    rejected_at(glob("size(1) align(1) const const"), 36, "not a piece")
    rejected_at(glob("size(1) align(1) units(1) const"), 39, "not a piece")
    var pieces: List[String] = [
        "addr(@g, 0)",
        "addr(g)",
        "units(-1)",
        "zeros(18446744073709551616)",
        "bytes(1)",
    ]
    for piece in pieces:
        rejected_at(glob(String("size(1) align(1) ", piece)), 30, "not a piece")
    rejected_at(
        one_func("global @g(%x: i8) size(1) align(1) {\n}\n"),
        11,
        "a global has no parameters",
    )
    rejected_at(
        one_func("global @g() -> i8 size(1) align(1) {\n}\n"),
        16,
        "a global has no results",
    )
    rejected_at(
        one_func("global @g() size(1) align(1) {\n^e:\n  ret @0\n}\n"),
        1,
        "a global has an empty body",
    )


def test_validation_checks_the_initializer() raises:
    assert_messages(
        messages(glob("size(8) align(1) const units(104, 105, 0)")), []
    )
    assert_messages(messages(glob("size(0) align(1)")), [])
    assert_messages(
        messages(
            globs(
                "size(4) align(4) units(7)",
                "size(16) align(8) addr(@a) addr(@a, 4)",
            )
        ),
        [],
    )
    assert_messages(
        messages(glob("size(16) align(8) addr(@g) addr(@g, 8)")), []
    )
    assert_messages(
        messages(glob("size(2) align(1) units(1, 2, 3)")), [size_over(3, 2)]
    )
    assert_messages(
        messages(glob("size(4) align(4) zeros(5)")), [size_over(5, 4)]
    )
    assert_messages(
        messages(glob("size(8) align(8) units(1) addr(@g)")), [size_over(9, 8)]
    )
    assert_messages(
        messages(glob("size(2) align(1) units(255, 256)")),
        ["the unit 256 of the initializer does not fit in 8 bits"],
    )
    assert_messages(
        messages(glob("size(8) align(8) addr(@h)")),
        [
            "the initializer's address of @h names no global, defined"
            " function or external declaration of its table"
        ],
    )
    assert_messages(
        messages(
            one_func(
                "global @g() size(8) align(8) addr(@f) {\n}\n\nfunc @f()"
                " {\n^e:\n  ret @0\n}\n"
            )
        ),
        [],
    )
    # So does an external declaration, variadic or not (the human's ruling
    # of 2026-12-05 on #182).
    assert_messages(
        messages(
            one_func(
                "global @g() size(16) align(8) addr(@abs) addr(@printf, 8)"
                " {\n}\n\nextern @abs(%x: i32) -> i32 {\n}\n\nextern"
                " @printf(%f: ptr, ...) -> i32 {\n}\n"
            )
        ),
        [],
    )
    assert_messages(
        messages(
            one_func(
                "global @a() size(1) align(1) {\n}\n\nmodule @dev() {\n  global"
                " @g() size(8) align(8) addr(@a) {\n  }\n\n}\n"
            )
        ),
        [
            "the initializer's address of @a names no global, defined"
            " function or external declaration of its table"
        ],
    )
    assert_messages(
        messages(
            one_func(
                "extern @ext() {\n}\n\nmodule @dev() {\n  global"
                " @g() size(8) align(8) addr(@ext) {\n  }\n\n}\n"
            )
        ),
        [
            "the initializer's address of @ext names no global, defined"
            " function or external declaration of its table"
        ],
    )


def test_validation_checks_the_memory_alignment_and_symbols() raises:
    assert_messages(
        messages(glob("memory(1) size(1) align(1)")),
        [
            "the global lives in memory 1, which the data layout does not"
            " declare"
        ],
    )
    var aligns: List[Int] = [3, 16_777_216]
    for a in aligns:
        assert_messages(
            messages(glob(String("size(1) align(", a, ")"))),
            [
                String(
                    "the global is aligned to ",
                    a,
                    (
                        " units: an alignment is a power of two no larger than"
                        " 16777215"
                    ),
                )
            ],
        )
    assert_messages(
        messages(
            one_func(
                "global @f() size(1) align(1) {\n}\n\nfunc @f() {\n^e:\n  ret"
                " @0\n}\n"
            )
        ),
        ["the symbol @f names more than one item"],
    )
    assert_messages(
        messages(
            one_func(
                "module @dev() {\n  global @g() memory(1) size(1) align(1) {\n "
                " }\n\n}\n"
            )
        ),
        [
            "the global lives in memory 1, which the data layout does not"
            " declare"
        ],
    )


def test_a_memory_of_16_bit_units_counts_its_own_units() raises:
    assert_messages(
        messages(
            glob_in(
                MEM16, "memory(1) size(3) align(2) units(65535) addr(@g, 1)"
            )
        ),
        [],
    )
    assert_messages(
        messages(glob_in(MEM16, "memory(1) size(1) align(1) units(65536)")),
        ["the unit 65536 of the initializer does not fit in 16 bits"],
    )
    assert_messages(
        messages(glob_in(MEM16, "memory(1) size(4) align(1) zeros(4)")), []
    )
    assert_messages(
        messages(
            String(
                "layout ",
                MEM16,
                "\n\n",
                globs(
                    "size(1) align(1)", "memory(1) size(3) align(1) addr(@a)"
                ),
            )
        ),
        [size_over(4, 3)],
    )
    # A declaration's address is a pointer of memory 0, four units here.
    assert_messages(
        messages(
            String(
                "layout ",
                MEM16,
                "\n\n",
                one_func(
                    "global @g() memory(1) size(1) align(1) addr(@ext)"
                    " {\n}\n\nextern @ext() {\n}\n"
                ),
            )
        ),
        [size_over(4, 1)],
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
