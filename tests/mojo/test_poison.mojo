"""`poison` (pmatos/funk#122), through the builder, the verifier, the parser and the
printer (`Op.decode` in `lean/Koan/Core/Text.lean`). It has no
attributes and no operands, so its name comes right before its
location: `%p: i32 = poison @0`. In text, a use that does not decode is
a parse error at the op's name (ADR-2026-10-29-2014); in IR that a
builder made, it is a validation error at the op and its location. The
port of funk's `crates/funk-ir/tests/poison.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.text.errors import TextPos
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from common import one_func, parse_err, parse_ok
from diag_checks import assert_no_diagnostics, shown


def widths() -> List[UInt32]:
    """The widths every op is tried at."""
    return [1, 7, 8, 16, 32, 33, 64, 128, 16_777_215]


def poison_text(w: UInt32) -> String:
    """`@f(%a: iW) -> iW`, which makes the poison `%p`, adds it to `%a`, and
    returns the sum."""
    var t = String(
        "func @f(%a: i{w}) -> i{w} {\n^entry:\n  %p: i{w} = poison @0\n"
    )
    t += "  %s: i{w} = add %a, %p @0\n  ret %s @0\n}\n"
    return one_func(t.replace("{w}", String(w)))


def poison_built(w: UInt32) -> Module:
    """The module of `poison_text`, made with the builder."""
    var t = int_type(w)
    var b = (
        Block("entry")
        .op(Op("poison", LocRef(0)).result("p", t.copy()))
        .op(
            Op("add", LocRef(0)).operand("a").operand("p").result("s", t.copy())
        )
        .op(Op("ret", LocRef(0)).operand("s"))
    )
    var m = Module()
    _ = m.locs.push(Location.unknown())
    return m^.func(Func("f").param("a", t.copy()).result(t^).block(b^))


def test_poison_parses_verifies_and_prints_at_any_width() raises:
    var reg = core_registry()
    for w in widths():
        var text = poison_text(w)
        var m = parse_ok(text)
        assert_no_diagnostics(verify(m, reg), String("i", w))
        assert_equal(print_module(m), text, String("i", w))
        assert_true(poison_built(w) == m, String("i", w))


def with_op(op: String) -> String:
    """`@f(%a: i32) -> i32` with one op on line 3, then `ret %a`."""
    return one_func(
        String(
            "func @f(%a: i32) -> i32 {\n^entry:\n  ",
            op,
            " @0\n  ret %a @0\n}\n",
        )
    )


def rejected_at_name(op: String, needle: String) raises:
    """Asserts that the parser rejects `op` at the name `poison`, for a reason
    that holds `needle`."""
    var e = parse_err(with_op(op))
    var col = 3
    var i = op.find(" = ")
    if i:
        col = i.value() + 6
    assert_true(e.pos == TextPos(3, col), String(op, ": ", e))
    assert_true(needle in e.reason, String(op, ": ", e, " lacks ", needle))
    assert_true(e.reason.startswith("op poison does not decode"), String(e))


def test_ill_typed_uses_of_poison_are_rejected_at_the_name() raises:
    rejected_at_name("%r: i32 = poison %a", "poison takes no operands")
    rejected_at_name("%r: i32 = poison %a, %a", "poison takes no operands")
    rejected_at_name("poison", "poison defines one value")
    rejected_at_name("%r: i32, %s: i32 = poison", "poison defines one value")
    rejected_at_name("%r: ptr = poison", "an integer, not a value of type ptr")
    rejected_at_name("%r: i32 = poison 0", "poison takes no attributes")
    rejected_at_name("%r: i32 = poison true", "poison takes no attributes")
    rejected_at_name("%r: i32 = poison @g", "poison takes no attributes")
    rejected_at_name('%r: i32 = poison "p"', "poison takes no attributes")


def rejected_at_op(var op: Op, needle: String) raises:
    """Asserts that the verifier rejects `op`, the second op of the entry
    block of `@f(%a: i32) -> i32`, with one diagnostic at the op and its
    location `@5`, for a reason that holds `needle`."""
    var here = LocRef(5)
    var c = Op("const", LocRef(0)).attr(Attr.int(1)).result("c", int_type(32))
    op.loc = here
    var f = (
        Func("f")
        .param("a", int_type(32))
        .result(int_type(32))
        .block(
            Block("entry").op(c^).op(op^).op(Op("ret", LocRef(0)).operand("a"))
        )
    )
    var m = Module()
    _ = m.locs.push(Location.unknown())
    _ = m.locs.insert(here, Location.name("here"))
    var ds = verify(m^.func(f^), core_registry())
    assert_equal(len(ds), 1, shown(ds))
    ref d = ds[0]
    assert_true(
        d.message.startswith("op poison does not match its registration"),
        String(d),
    )
    assert_true(needle in d.message, String(d, " lacks ", needle))
    assert_true(
        d.func == Optional(String("f"))
        and d.block == Optional(String("entry"))
        and d.op == Optional(1)
        and d.loc == Optional(here),
        String(d),
    )


def poison() -> Op:
    """A `poison` with no parts yet."""
    return Op("poison", LocRef(0))


def test_the_verifier_rejects_ill_typed_poisons_that_a_builder_made() raises:
    var i32 = int_type(32)
    assert_true(
        len(verify(poison_built(32), core_registry())) == 0,
        "a poison that the builder made is valid",
    )
    rejected_at_op(
        poison().operand("a").result("r", i32.copy()),
        "poison takes no operands",
    )
    rejected_at_op(poison(), "poison defines one value")
    rejected_at_op(
        poison().result("r", i32.copy()).result("s", i32.copy()),
        "poison defines one value",
    )
    var attrs: List[Attr] = [Attr.int(0), Attr.word("nsw"), Attr.sym("g")]
    for attr in attrs:
        rejected_at_op(
            poison().attr(attr.copy()).result("r", i32.copy()),
            "poison takes no attributes",
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
