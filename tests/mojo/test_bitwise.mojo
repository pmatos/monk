"""The bitwise ops `and`, `or` and `xor`, and the shifts `shl`, `lshr` and
`ashr` (pmatos/funk#15), through the builder, the verifier, the parser and the
printer (`plainBinOps` and `Op.decode` in `lean/Koan/Core/Text.lean`).
In text, a use that does not decode is a parse error at the op's name
(ADR-2026-10-29-2014); in IR that a builder made, it is a validation
error at the op and its location. None of the six has flags. The port of
funk's `crates/funk-ir/tests/bitwise.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.bitwise import bitwise_ops, shift_ops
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
from common_op_verify import built, rejected_at_op, verify_op
from diag_checks import assert_no_diagnostics


def ops() -> List[String]:
    """The six ops: the bitwise ops, then the shifts."""
    var out = bitwise_ops()
    out.extend(shift_ops())
    return out^


def widths() -> List[UInt32]:
    """The widths every op is tried at."""
    return [1, 7, 8, 16, 32, 33, 64, 128, 16_777_215]


def every_op_text(w: UInt32) -> String:
    """`@f(%a: iW, %b: iW) -> iW`: each op of `%a` and `%b` in turn, then
    `ret` of the last result."""
    var text = String(
        "func @f(%a: i", w, ", %b: i", w, ") -> i", w, " {\n^entry:\n"
    )
    var all = ops()
    for n in range(len(all)):
        text += String("  %r", n, ": i", w, " = ", all[n], " %a, %b @0\n")
    text += "  ret %r5 @0\n}\n"
    return one_func(text)


def every_op_built(w: UInt32) -> Module:
    """The module of `every_op_text`, made with the builder."""
    var t = int_type(w)
    var b = Block("entry")
    var all = ops()
    for n in range(len(all)):
        var o = Op(all[n], LocRef(0)).operand("a").operand("b")
        b = b^.op(o^.result(String("r", n), t.copy()))
    b = b^.op(Op("ret", LocRef(0)).operand("r5"))
    var f = Func("f").param("a", t.copy()).param("b", t.copy()).result(t^)
    var m = Module()
    _ = m.locs.push(Location.unknown())
    return m^.func(f^.block(b^))


def test_every_op_parses_verifies_and_prints_at_any_width() raises:
    var reg = core_registry()
    for w in widths():
        var text = every_op_text(w)
        var m = parse_ok(text)
        assert_no_diagnostics(verify(m, reg), String("i", w))
        assert_equal(print_module(m), text, String("i", w))
        assert_true(every_op_built(w) == m, String("i", w))


def test_a_shift_by_n_or_more_is_valid() raises:
    # Such a shift gives poison when it runs, which is not an error.
    var reg = core_registry()
    var cases: List[Tuple[UInt32, String]] = [
        (UInt32(1), String("true")),
        (UInt32(8), String("8")),
        (UInt32(8), String("-1")),
        (UInt32(32), String("-2147483648")),
        (UInt32(64), String("64")),
    ]
    for c in cases:
        var w = c[0]
        ref n = c[1]
        for op in shift_ops():
            var text = one_func(
                String(
                    "func @f(%a: i",
                    w,
                    ") -> i",
                    w,
                    " {\n^entry:\n  %n: i",
                    w,
                    " = const ",
                    n,
                    " @0\n  %r: i",
                    w,
                    " = ",
                    op,
                    " %a, %n @0\n  ret %r @0\n}\n",
                )
            )
            var m = parse_ok(text)
            assert_no_diagnostics(
                verify(m, reg), String(op, " by ", n, " at i", w)
            )
            assert_equal(print_module(m), text)


def with_op(op: String) -> String:
    """`@f(%a: i32, %b: i64, %p: ptr) -> i32` with one op on line 3, then
    `ret %a`."""
    return one_func(
        String(
            "func @f(%a: i32, %b: i64, %p: ptr) -> i32 {\n^entry:\n  ",
            op,
            " @0\n  ret %a @0\n}\n",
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


def test_ill_typed_uses_are_rejected_at_the_name() raises:
    var types = "takes two operands of one integer type"
    for op in ops():
        rejected_at_name(String("%r: i32 = ", op, " %a, %b"), op, types)
        rejected_at_name(String("%r: i64 = ", op, " %a, %a"), op, types)
        rejected_at_name(String("%r: i64 = ", op, " %b, %a"), op, types)
        rejected_at_name(String("%r: i32 = ", op, " %a"), op, types)
        rejected_at_name(String("%r: i32 = ", op, " %a, %a, %a"), op, types)
        rejected_at_name(String(op, " %a, %a"), op, types)
        rejected_at_name(
            String("%r: i32, %s: i32 = ", op, " %a, %a"), op, types
        )
        rejected_at_name(String("%r: ptr = ", op, " %p, %p"), op, types)


def test_a_flag_or_any_attribute_is_rejected_at_the_name() raises:
    var none = "takes no attributes"
    var attr_texts: List[String] = [
        "nuw",
        "nsw",
        "nuw nsw",
        "exact",
        "nuw exact",
        "1",
        '"nuw"',
        "@nuw",
    ]
    for op in ops():
        for attrs in attr_texts:
            rejected_at_name(
                String("%r: i32 = ", op, " ", attrs, " %a, %a"), op, none
            )
        # An attribute is checked before the types, as Lean's `bare` does.
        rejected_at_name(String("%r: i64 = ", op, " nuw %a, %a"), op, none)


def test_the_verifier_rejects_ill_typed_uses_that_a_builder_made() raises:
    """The uses that the parser rejects in the two tests above, made with the
    builder."""
    var i32 = int_type(32)
    var i64 = int_type(64)
    var ptr = Type.word("ptr")
    var types = "takes two operands of one integer type"
    var none = List[Attr]()
    for op in ops():
        var ok = built(op, none, ["a", "c"], [i32.copy()])
        assert_no_diagnostics(verify_op(ok^), op)
        rejected_at_op(built(op, none, ["a", "b"], [i32.copy()]), types)
        rejected_at_op(built(op, none, ["a", "c"], [i64.copy()]), types)
        rejected_at_op(built(op, none, ["b", "a"], [i64.copy()]), types)
        rejected_at_op(built(op, none, ["a"], [i32.copy()]), types)
        rejected_at_op(built(op, none, ["a", "a", "a"], [i32.copy()]), types)
        rejected_at_op(built(op, none, ["a", "c"], List[Type]()), types)
        rejected_at_op(
            built(op, none, ["a", "a"], [i32.copy(), i32.copy()]), types
        )
        rejected_at_op(built(op, none, ["p", "p"], [ptr.copy()]), types)
        var attr_sets: List[List[Attr]] = [
            [Attr.word("nuw")],
            [Attr.word("nsw")],
            [Attr.word("nuw"), Attr.word("nsw")],
            [Attr.word("exact")],
            [Attr.int(1)],
            [Attr.string("nuw")],
            [Attr.sym("nuw")],
        ]
        for attrs in attr_sets:
            var o = built(op, attrs, ["a", "a"], [i32.copy()])
            rejected_at_op(o^, "takes no attributes")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
