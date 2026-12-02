"""The branches `br` and `cond_br` (pmatos/funk#19) through the builder, the parser,
the printer and the verifier (`Op.decode` in `lean/Koan/Core/Text.lean`).
In text, a use that does not decode, such as a `cond_br` whose condition
is not `i1`, is a parse error at the op's name (ADR-2026-10-29-2014); in
IR that a builder made, it is a validation error at the op and its
location. `test_branch_verify.mojo` holds the rules of the control-flow
graph. The port of funk's `crates/funk-ir/tests/branch.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.text.errors import TextPos
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from common import one_func, parse_err, parse_ok
from diag_checks import assert_no_diagnostics, shown


def widths() -> List[UInt32]:
    """The widths every op is tried at."""
    return [1, 7, 8, 16, 32, 33, 64, 128, 16_777_215]


def loop_text(w: UInt32) -> String:
    """A loop that passes values of `iW` round it: `@f(%n: iW, %c: i1) -> iW`
    goes to `^loop` with `%n` and `%c`, which swaps its two `iW` arguments
    each time round until its `i1` argument is `false`, then returns one."""
    var t = String(
        "func @f(%n: i{w}, %c: i1) -> i{w} {\n",
        "^entry:\n",
        "  %z: i{w} = freeze %n @0\n",
        "  br ^loop(%n, %z, %c) @0\n",
        "^loop(%a: i{w}, %b: i{w}, %go: i1):\n",
        "  %f: i1 = const false @0\n",
        "  cond_br %go, ^loop(%b, %a, %f), ^exit(%a, %a) @0\n",
        "^exit(%r: i{w}, %s: i{w}):\n",
        "  ret %s @0\n",
        "}\n",
    )
    return one_func(t.replace("{w}", String(w)))


def loop_built(w: UInt32) -> Module:
    """The module of `loop_text`, made with the builder."""
    var t = int_type(w)
    var i1 = int_type(1)
    var at = LocRef(0)
    var f = (
        Func("f")
        .param("n", t.copy())
        .param("c", i1.copy())
        .result(t.copy())
        .block(
            Block("entry")
            .op(Op("freeze", at).operand("n").result("z", t.copy()))
            .op(Op("br", at).succ("loop", ["n", "z", "c"]))
        )
        .block(
            Block("loop")
            .param("a", t.copy())
            .param("b", t.copy())
            .param("go", i1.copy())
            .op(Op("const", at).attr(Attr.word("false")).result("f", i1^))
            .op(
                Op("cond_br", at)
                .operand("go")
                .succ("loop", ["b", "a", "f"])
                .succ("exit", ["a", "a"])
            )
        )
        .block(
            Block("exit")
            .param("r", t.copy())
            .param("s", t^)
            .op(Op("ret", at).operand("s"))
        )
    )
    var m = Module()
    _ = m.locs.push(Location.unknown())
    return m^.func(f^)


def test_branches_parse_verify_and_print_at_any_width() raises:
    var reg = core_registry()
    for w in widths():
        var text = loop_text(w)
        var m = parse_ok(text)
        assert_no_diagnostics(verify(m, reg), String("i", w))
        assert_equal(print_module(m), text, String("i", w))
        assert_true(loop_built(w) == m, String("i", w))


def test_the_spec_s_sum_is_valid() raises:
    # `@sum` of `lean/Koan/Text/Example.lean`, with its locations; its
    # `@sum10`, which calls it, is in `test_call.mojo`.
    var text = String(
        "func @sum(%n: i32) -> i32 {\n",
        "^entry:\n",
        "  %zero: i32 = const 0 @1\n",
        "  br ^loop(%zero, %zero) @1\n",
        "^loop(%i: i32, %acc: i32):\n",
        "  %done: i1 = icmp sge %i, %n @2\n",
        "  cond_br %done, ^exit(%acc), ^body @2\n",
        "^body:\n",
        "  %acc1: i32 = add nsw %acc, %i @3\n",
        "  %one: i32 = const 1 @3\n",
        "  %i1: i32 = add nsw %i, %one @3\n",
        "  br ^loop(%i1, %acc1) @3\n",
        "^exit(%r: i32):\n",
        "  ret %r @4\n",
        "}\n",
        "\n",
        "locs {\n",
        "  @0 = unknown\n",
        '  @1 = "sum.c":2:3 to 2:15\n',
        '  @2 = "sum.c":3:10 to 3:16\n',
        '  @3 = "sum.c":4:5 to 4:17\n',
        '  @4 = "sum.c":6:3 to 6:14\n',
        "}\n",
    )
    var m = parse_ok(text)
    assert_no_diagnostics(verify(m, core_registry()), "@sum")
    assert_equal(print_module(m), text)


def test_successors_may_repeat_a_block_or_a_value() raises:
    # Both successors of a `cond_br` may name one block, with other values,
    # and one value may go to several arguments.
    var text = one_func(
        String(
            "func @f(%a: i8, %b: i8, %c: i1) -> i8 {\n",
            "^entry:\n",
            "  cond_br %c, ^j(%a, %b), ^j(%b, %b) @0\n",
            "^j(%x: i8, %y: i8):\n",
            "  br ^k(%x, %x, %y) @0\n",
            "^k(%p: i8, %q: i8, %r: i8):\n",
            "  ret %r @0\n",
            "}\n",
        )
    )
    var m = parse_ok(text)
    assert_no_diagnostics(verify(m, core_registry()), "repeats")
    assert_equal(print_module(m), text)


def test_a_successor_that_validation_rejects_still_parses() raises:
    # A successor's label and arguments are not decoded: an unknown block, a
    # value the function does not define and a wrong count all parse, and
    # print as they were written (ADR-2026-10-29-2014).
    var lines: List[String] = [
        "br ^nowhere",
        "br ^b(%undefined)",
        "br ^b(%a, %a)",
        "br ^entry(%a)",
        "br ^b, ^b",
        "cond_br %c, ^b(%a)",
        "cond_br %c, ^b(%a), ^b(%a), ^b(%a)",
    ]
    for line in lines:
        var text = one_func(
            String(
                "func @f(%a: i8, %c: i1) -> i8 {\n^entry:\n  ",
                line,
                " @0\n^b(%x: i8):\n  ret %x @0\n}\n",
            )
        )
        var m = parse_ok(text)
        assert_equal(print_module(m), text)
        assert_true(len(verify(m, core_registry())) > 0, line)


def with_op(op: String) -> String:
    """`@f(%a: i32, %b: i64, %p: ptr, %c: i1, %d: i1)` with one op on line 3,
    and a block `^b` that takes no arguments."""
    return one_func(
        String(
            "func @f(%a: i32, %b: i64, %p: ptr, %c: i1, %d: i1) {\n^entry:\n  ",
            op,
            " @0\n^b:\n  ret @0\n}\n",
        )
    )


def rejected_at_name(op: String, name: String, needle: String) raises:
    """Asserts that the parser rejects `op` at its name, for a reason that
    holds `needle`."""
    var e = parse_err(with_op(op))
    var col = 3
    var i = op.find(" = ")
    if i:
        col = i.value() + 6
    assert_true(e.pos == TextPos(3, col), String(op, ": ", e))
    assert_true(needle in e.reason, String(op, ": ", e, " lacks ", needle))
    assert_true(
        e.reason.startswith(String("op ", name, " does not decode")), String(e)
    )


def test_a_cond_br_on_anything_but_one_i1_does_not_decode() raises:
    var why = "cond_br takes one operand, its i1 condition"
    var ops: List[String] = [
        "cond_br %a, ^b, ^b",
        "cond_br %b, ^b, ^b",
        "cond_br %p, ^b, ^b",
        "cond_br ^b, ^b",
        "cond_br %c, %d, ^b, ^b",
        "cond_br %c, %c, ^b, ^b",
        "cond_br %a, %c, ^b, ^b",
    ]
    for op in ops:
        rejected_at_name(op, "cond_br", why)


def test_a_br_with_an_operand_does_not_decode() raises:
    var ops: List[String] = [
        "br %a, ^b",
        "br %c, ^b",
        "br %c, %d, ^b",
        "br %p, ^b",
    ]
    for op in ops:
        rejected_at_name(op, "br", "br takes no operands")


def test_a_branch_with_a_result_or_an_attribute_does_not_decode() raises:
    var branches: List[Tuple[String, String]] = [
        (String("br"), String("^b")),
        (String("cond_br"), String("%c, ^b, ^b")),
    ]
    var results: List[String] = ["%r: i1", "%r: i32", "%r: i32, %s: i32"]
    var attrs: List[String] = [
        "nsw",
        "exact",
        "likely",
        "1",
        '"s"',
        "@f",
        "w()",
        "true",
    ]
    for br in branches:
        ref name = br[0]
        ref rest = br[1]
        for result in results:
            var op = String(result, " = ", name, " ", rest)
            rejected_at_name(op, name, String(name, " defines no values"))
        for attr in attrs:
            var op = String(name, " ", attr, " ", rest)
            rejected_at_name(op, name, String(name, " takes no attributes"))


def test_an_undefined_condition_is_rejected_at_the_operand() raises:
    var e = parse_err(with_op("cond_br %nope, ^b, ^b"))
    assert_true(e.pos == TextPos(3, 11), String(e))
    assert_true("value %nope is not defined in @f" in e.reason, String(e))


def with_built(var op: Op) -> Module:
    """The text `@f(%a: i32, %c: i1)` whose entry block holds one op made with
    the builder, and whose block `^b` returns."""
    var f = (
        Func("f")
        .param("a", int_type(32))
        .param("c", int_type(1))
        .block(Block("entry").op(op^))
        .block(Block("b").op(Op("ret", LocRef(0))))
    )
    var m = Module()
    _ = m.locs.push(Location.unknown())
    _ = m.locs.push(Location.name("branch"))
    return m^.func(f^)


def located(var op: Op, why: String) raises:
    """Asserts that the verifier rejects the branch `op` of `with_built` with
    one diagnostic at the op and its location `@1`, for the reason `why`."""
    var here = LocRef(1)
    var name = op.name
    var ds = verify(with_built(op^), core_registry())
    assert_equal(len(ds), 1, shown(ds))
    ref d = ds[0]
    assert_true(
        d.message.startswith(
            String("op ", name, " does not match its registration: ", why)
        ),
        String(d),
    )
    assert_true(
        d.func == Optional(String("f"))
        and d.block == Optional(String("entry"))
        and d.op == Optional(0)
        and d.loc == Optional(here),
        String(d),
    )


def test_ill_typed_branches_made_with_the_builder_are_located_validation_errors() raises:
    var here = LocRef(1)
    located(
        Op("cond_br", here)
        .operand("a")
        .succ("b", List[String]())
        .succ("b", List[String]()),
        "cond_br takes one operand, its i1 condition, not (i32)",
    )
    located(
        Op("cond_br", here).succ("b", List[String]()).succ("b", List[String]()),
        "cond_br takes one operand, its i1 condition, not ()",
    )
    located(
        Op("br", here).operand("c").succ("b", List[String]()),
        "br takes no operands, not (i1)",
    )
    located(
        Op("br", here).result("r", int_type(1)).succ("b", List[String]()),
        "br defines no values",
    )
    located(
        Op("cond_br", here)
        .attr(Attr.word("likely"))
        .operand("c")
        .succ("b", List[String]())
        .succ("b", List[String]()),
        "cond_br takes no attributes",
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
