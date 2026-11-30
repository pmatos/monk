"""The printer writes the bytes that the spec's own checks fix (`#guard`s
in `lean/Koan/Text/Example.lean`). Printing needs no registry, so these
modules are printed without one. The port of funk's
`crates/funk-ir/tests/print_spec.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.types import int_type
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import OP, ROOT, Block, Body, Op, Part, Region
from monk_ir.ir.location import (
    LocEntry,
    LocRef,
    LocTable,
    Location,
    SourceRange,
)
from monk_ir.ir.module import Func, Item, Module, NestedModule
from monk_ir.text.printer import print_func, print_module, print_op


def range(
    file: String, l1: UInt32, c1: UInt32, l2: UInt32, c2: UInt32
) -> Location:
    """The location `"file":l1:c1 to l2:c2`."""
    return Location.range(SourceRange(file, l1, c1, l2, c2))


def l(n: UInt32) -> LocRef:
    """The location reference `@n`."""
    return LocRef(n)


def sum_module() -> Module:
    """The module of the spec's example: `@sum` and `@sum10`."""
    var i32 = int_type(32)
    var i1 = int_type(1)
    var sum = (
        Func("sum")
        .param("n", i32.copy())
        .result(i32.copy())
        .block(
            Block("entry")
            .op(Op("const", l(1)).attr(Attr.int(0)).result("zero", i32.copy()))
            .op(Op("br", l(1)).succ("loop", ["zero", "zero"]))
        )
        .block(
            Block("loop")
            .param("i", i32.copy())
            .param("acc", i32.copy())
            .op(
                Op("icmp", l(2))
                .attr(Attr.word("sge"))
                .operand("i")
                .operand("n")
                .result("done", i1.copy())
            )
            .op(
                Op("cond_br", l(2))
                .operand("done")
                .succ("exit", ["acc"])
                .succ("body", List[String]())
            )
        )
        .block(
            Block("body")
            .op(
                Op("add", l(3))
                .attr(Attr.word("nsw"))
                .operand("acc")
                .operand("i")
                .result("acc1", i32.copy())
            )
            .op(Op("const", l(3)).attr(Attr.int(1)).result("one", i32.copy()))
            .op(
                Op("add", l(3))
                .attr(Attr.word("nsw"))
                .operand("i")
                .operand("one")
                .result("i1", i32.copy())
            )
            .op(Op("br", l(3)).succ("loop", ["i1", "acc1"]))
        )
        .block(
            Block("exit")
            .param("r", i32.copy())
            .op(Op("ret", l(4)).operand("r"))
        )
    )
    var sum10 = (
        Func("sum10")
        .result(i32.copy())
        .block(
            Block("entry")
            .op(Op("const", l(5)).attr(Attr.int(10)).result("ten", i32.copy()))
            .op(
                Op("call", l(6))
                .attr(Attr.sym("sum"))
                .operand("ten")
                .result("s", i32^)
            )
            .op(Op("ret", l(0)).operand("s"))
        )
    )
    var locs = LocTable()
    _ = locs.push(Location.unknown())
    _ = locs.push(range("sum.c", 2, 3, 2, 15))
    _ = locs.push(range("sum.c", 3, 10, 3, 16))
    _ = locs.push(range("sum.c", 4, 5, 4, 17))
    _ = locs.push(range("sum.c", 6, 3, 6, 14))
    _ = locs.push(range("main.c", 2, 19, 2, 21))
    _ = locs.push(range("main.c", 2, 15, 2, 22))
    var m = Module()
    m.locs = locs^
    return m^.func(sum^).func(sum10^)


def test_the_sum_example_prints_as_the_spec_says() raises:
    var lines: List[String] = [
        "func @sum(%n: i32) -> i32 {",
        "^entry:",
        "  %zero: i32 = const 0 @1",
        "  br ^loop(%zero, %zero) @1",
        "^loop(%i: i32, %acc: i32):",
        "  %done: i1 = icmp sge %i, %n @2",
        "  cond_br %done, ^exit(%acc), ^body @2",
        "^body:",
        "  %acc1: i32 = add nsw %acc, %i @3",
        "  %one: i32 = const 1 @3",
        "  %i1: i32 = add nsw %i, %one @3",
        "  br ^loop(%i1, %acc1) @3",
        "^exit(%r: i32):",
        "  ret %r @4",
        "}",
        "",
        "func @sum10() -> i32 {",
        "^entry:",
        "  %ten: i32 = const 10 @5",
        "  %s: i32 = call @sum %ten @6",
        "  ret %s @0",
        "}",
        "",
        "locs {",
        "  @0 = unknown",
        '  @1 = "sum.c":2:3 to 2:15',
        '  @2 = "sum.c":3:10 to 3:16',
        '  @3 = "sum.c":4:5 to 4:17',
        '  @4 = "sum.c":6:3 to 6:14',
        '  @5 = "main.c":2:19 to 2:21',
        '  @6 = "main.c":2:15 to 2:22',
        "}",
        "",
    ]
    assert_equal(print_module(sum_module()), String("\n").join(lines))


def test_a_region_prints_two_spaces_deeper_than_its_op() raises:
    var body = Body()
    var inner = body.add_region(
        Region([Block("inner").op(Op("ret", LocRef(0)))])
    )
    var op = Op("br", LocRef(7)).region(inner)
    body.blocks.append(Block("host").op(op^))
    assert_equal(
        print_op(body, Part(OP, ROOT, 0, 0), 2),
        "  br {\n    ^inner:\n      ret @0\n  } @7\n",
    )


def test_a_region_names_its_kind_after_its_brace() raises:
    var body = Body()
    var graph = body.add_region(Region(List[Block]()).with_kind("toy.graph"))
    var plain = body.add_region(Region(List[Block]()))
    var op = Op("br", LocRef(7)).region(graph).region(plain)
    body.blocks.append(Block("host").op(op^))
    assert_equal(
        print_op(body, Part(OP, ROOT, 0, 0), 2),
        "  br { toy.graph\n  } {\n  } @7\n",
    )


def test_symbols_that_are_not_words_are_quoted() raises:
    var f = Func("1").block(
        Block("entry")
        .op(Op("call", LocRef(0)).attr(Attr.sym("a b")))
        .op(Op("ret", LocRef(0)))
    )
    assert_equal(
        print_func(f),
        'func @"1"() {\n^entry:\n  call @"a b" @0\n  ret @0\n}\n',
    )


def test_an_applied_word_with_no_arguments_is_not_the_word() raises:
    assert_equal(String(Attr.app("h", List[Attr]())), "h()")
    assert_equal(String(Attr.word("h")), "h")


def test_every_text_ends_with_a_line_feed() raises:
    assert_equal(print_module(Module()), "locs {\n}\n")
    assert_true(print_module(sum_module()).endswith("\n"))


def test_a_nested_module_prints_its_body_two_spaces_deeper() raises:
    var k = Func("k").block(Block("entry").op(Op("ret", LocRef(0))))
    var m = Module()
    var dev = m.add_nested(NestedModule("dev", ["gpu"], [Item.func(k^)]))
    m.items.append(Item.module(dev))
    var none = m.add_nested(NestedModule("none"))
    m.items.append(Item.module(none))
    m.locs = LocTable([LocEntry(LocRef(0), Location.unknown())])
    assert_equal(
        print_module(m),
        "module @dev() {\n  dialects gpu\n\n  func @k() {\n  ^entry:\n"
        + "    ret @0\n  }\n\n}\n\n"
        + "module @none() {\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
