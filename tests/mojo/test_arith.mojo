"""`add`, `sub` and `mul` with their flags, and `freeze` (pmatos/funk#14), through the
builder, the verifier, the parser and the printer (`Op.decode` in
`lean/Koan/Core/Text.lean`). In text, a use that does not decode is a
parse error at the op's name (ADR-2026-10-29-2014); in IR that a builder
made, it is a validation error at the op and its location. The port of
funk's `crates/funk-ir/tests/arith.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.arith import wrap_flag_sets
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
from common_op_verify import built, rejected_at_op, verify_op, words
from diag_checks import assert_no_diagnostics


def ops() -> List[String]:
    """The three ops."""
    return ["add", "sub", "mul"]


def widths() -> List[UInt32]:
    """The widths every op is tried at."""
    return [1, 7, 8, 16, 32, 33, 64, 128, 16_777_215]


def spelled(op: String, flags: List[String]) -> String:
    """The text of `op` with the flags `flags`, as in `add nuw nsw`."""
    var s = op
    for f in flags:
        s += String(" ", f)
    return s^


def joined(flags: List[String]) -> String:
    """The flags, as Rust's `{:?}` of a slice shows them, for messages."""
    var s = String("[")
    for i in range(len(flags)):
        s += String(", " if i > 0 else "", '"', flags[i], '"')
    return s + "]"


def every_op_text(w: UInt32) -> String:
    """`@f(%a: iW, %b: iW) -> iW`: each op with each set of flags, then
    `freeze` of the last result, which it returns."""
    var text = String(
        "func @f(%a: i", w, ", %b: i", w, ") -> i", w, " {\n^entry:\n"
    )
    var n = 0
    for op in ops():
        for flags in wrap_flag_sets():
            text += String(
                "  %r", n, ": i", w, " = ", spelled(op, flags), " %a, %b @0\n"
            )
            n += 1
    text += String("  %f: i", w, " = freeze %r", n - 1, " @0\n  ret %f @0\n}\n")
    return one_func(text)


def every_op_built(w: UInt32) -> Module:
    """The module of `every_op_text`, made with the builder."""
    var t = int_type(w)
    var b = Block("entry")
    var n = 0
    for op in ops():
        for flags in wrap_flag_sets():
            var o = Op(op, LocRef(0))
            for f in flags:
                o = o^.attr(Attr.word(f))
            b = b^.op(
                o^.operand("a").operand("b").result(String("r", n), t.copy())
            )
            n += 1
    var freeze = Op("freeze", LocRef(0)).operand(String("r", n - 1))
    b = b^.op(freeze^.result("f", t.copy()))
    b = b^.op(Op("ret", LocRef(0)).operand("f"))
    var f = Func("f").param("a", t.copy()).param("b", t.copy()).result(t^)
    var m = Module()
    _ = m.locs.push(Location.unknown())
    return m^.func(f^.block(b^))


def test_every_op_and_set_of_flags_parses_verifies_and_prints_at_any_width() raises:
    var reg = core_registry()
    for w in widths():
        var text = every_op_text(w)
        var m = parse_ok(text)
        assert_no_diagnostics(verify(m, reg), String("i", w))
        assert_equal(print_module(m), text, String("i", w))
        assert_true(every_op_built(w) == m, String("i", w))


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


def test_ill_typed_uses_of_add_sub_and_mul_are_rejected_at_the_name() raises:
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
        rejected_at_name(
            String("%r: i32 = ", op, " nsw nuw %a, %a"), op, "nuw before nsw"
        )
        rejected_at_name(
            String("%r: i32 = ", op, " nuw nsw nuw %a, %a"),
            op,
            "nuw more than once",
        )
        rejected_at_name(
            String("%r: i32 = ", op, " nuw nuw %a, %a"),
            op,
            "nuw more than once",
        )
        rejected_at_name(
            String("%r: i32 = ", op, " nsw nsw %a, %a"),
            op,
            "nsw more than once",
        )
        rejected_at_name(
            String("%r: i32 = ", op, " exact %a, %a"), op, "not exact"
        )
        rejected_at_name(
            String("%r: i32 = ", op, " nuw exact %a, %a"), op, "not exact"
        )
        rejected_at_name(
            String("%r: i32 = ", op, " wrap %a, %a"), op, "not wrap"
        )
        rejected_at_name(
            String("%r: i32 = ", op, " 1 %a, %a"),
            op,
            "attributes are its flags",
        )
        rejected_at_name(
            String("%r: i32 = ", op, ' "nsw" %a, %a'),
            op,
            "attributes are its flags",
        )
        rejected_at_name(
            String("%r: i32 = ", op, " @nsw %a, %a"),
            op,
            "attributes are its flags",
        )


def test_ill_typed_uses_of_freeze_are_rejected_at_the_name() raises:
    var types = "freeze takes one operand of an integer type"
    rejected_at_name("%r: i64 = freeze %a", "freeze", types)
    rejected_at_name("%r: i32 = freeze %b", "freeze", types)
    rejected_at_name("%r: i32 = freeze %a, %a", "freeze", types)
    rejected_at_name("%r: i32 = freeze", "freeze", types)
    rejected_at_name("freeze %a", "freeze", types)
    rejected_at_name("%r: i32, %s: i32 = freeze %a", "freeze", types)
    rejected_at_name("%r: ptr = freeze %p", "freeze", types)
    rejected_at_name(
        "%r: i32 = freeze nsw %a", "freeze", "freeze takes no attributes"
    )
    rejected_at_name(
        "%r: i32 = freeze 0 %a", "freeze", "freeze takes no attributes"
    )


def test_the_flags_have_one_spelling_and_one_order() raises:
    var cases: List[Tuple[String, Bool]] = [
        (String(""), True),
        (String("nuw"), True),
        (String("nsw"), True),
        (String("nuw nsw"), True),
        (String("nsw nuw"), False),
        (String("nuw nuw"), False),
        (String("nsw nsw"), False),
        (String("exact"), False),
    ]
    var reg = core_registry()
    for c in cases:
        for op in ops():
            var line = String("%r: i32 = ", op, " ", c[0], " %a, %a").replace(
                "  ", " "
            )
            var text = with_op(line)
            var parsed: Optional[Module] = None
            var why = String()
            try:
                parsed = parse(text, reg)
            except e:
                why = String(e)
            assert_equal(Bool(parsed), c[1], String(line, ": ", why))
            if parsed:
                assert_equal(print_module(parsed.value()), text)


def test_the_verifier_rejects_ill_typed_add_sub_and_mul_that_a_builder_made() raises:
    """The uses that the parser rejects in
    `ill_typed_uses_of_add_sub_and_mul_are_rejected_at_the_name`, made with
    the builder."""
    var i32 = int_type(32)
    var i64 = int_type(64)
    var ptr = Type.word("ptr")
    var types = "takes two operands of one integer type"
    for op in ops():
        for flags in wrap_flag_sets():
            var attrs = words(flags)
            var ok = built(op, attrs, ["a", "c"], [i32.copy()])
            assert_no_diagnostics(
                verify_op(ok^), String(op, " ", joined(flags))
            )
            rejected_at_op(built(op, attrs, ["a", "b"], [i32.copy()]), types)
            rejected_at_op(built(op, attrs, ["a", "c"], [i64.copy()]), types)
        var none = List[Attr]()
        rejected_at_op(built(op, none, ["b", "a"], [i64.copy()]), types)
        rejected_at_op(built(op, none, ["a"], [i32.copy()]), types)
        rejected_at_op(built(op, none, ["a", "a", "a"], [i32.copy()]), types)
        rejected_at_op(built(op, none, ["a", "c"], List[Type]()), types)
        rejected_at_op(
            built(op, none, ["a", "a"], [i32.copy(), i32.copy()]), types
        )
        rejected_at_op(built(op, none, ["p", "p"], [ptr.copy()]), types)
        var flag = "its flags nuw and nsw"
        var cases: List[Tuple[List[Attr], String]] = [
            (words(["nsw", "nuw"]), String("nuw before nsw")),
            (words(["nuw", "nsw", "nuw"]), String("nuw more than once")),
            (words(["nuw", "nuw"]), String("nuw more than once")),
            (words(["nsw", "nsw"]), String("nsw more than once")),
            (words(["exact"]), String("not exact")),
            (words(["nuw", "exact"]), String("not exact")),
            (words(["wrap"]), String("not wrap")),
            (List[Attr]([Attr.int(1)]), String(flag)),
            (List[Attr]([Attr.string("nsw")]), String(flag)),
            (List[Attr]([Attr.sym("nsw")]), String(flag)),
        ]
        for c in cases:
            var o = built(op, c[0], ["a", "a"], [i32.copy()])
            rejected_at_op(o^, c[1])


def test_the_verifier_rejects_ill_typed_freezes_that_a_builder_made() raises:
    """The uses that the parser rejects in
    `ill_typed_uses_of_freeze_are_rejected_at_the_name`, made with the
    builder."""
    var i32 = int_type(32)
    var i64 = int_type(64)
    var ptr = Type.word("ptr")
    var none = List[Attr]()
    var ok = built("freeze", none, ["c"], [i32.copy()])
    assert_no_diagnostics(verify_op(ok^), "freeze")
    var types = "freeze takes one operand of an integer type"
    rejected_at_op(built("freeze", none, ["a"], [i64.copy()]), types)
    rejected_at_op(built("freeze", none, ["b"], [i32.copy()]), types)
    rejected_at_op(built("freeze", none, ["a", "a"], [i32.copy()]), types)
    rejected_at_op(built("freeze", none, List[String](), [i32.copy()]), types)
    rejected_at_op(built("freeze", none, ["a"], List[Type]()), types)
    rejected_at_op(
        built("freeze", none, ["a"], [i32.copy(), i32.copy()]), types
    )
    rejected_at_op(built("freeze", none, ["p"], [ptr.copy()]), types)
    var attr_sets: List[List[Attr]] = [words(["nsw"]), [Attr.int(0)]]
    for attrs in attr_sets:
        var o = built("freeze", attrs, ["a"], [i32.copy()])
        rejected_at_op(o^, "freeze takes no attributes")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
