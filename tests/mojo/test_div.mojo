"""Division and remainder: `sdiv` and `udiv` with and without `exact`,
`srem` and `urem` (pmatos/funk#18), through the builder, the verifier, the parser
and the printer (`Op.decode` and `decodeExact` in
`lean/Koan/Core/Text.lean`). In text, a use that does not decode is a
parse error at the op's name (ADR-2026-10-29-2014); in IR that a builder
made, it is a validation error at the op and its location. The port of
funk's `crates/funk-ir/tests/div.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.div import division_ops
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


def spellings() -> List[List[String]]:
    """Each op as the text writes it, with each set of its flags: `sdiv`,
    `sdiv exact`, `udiv`, `udiv exact`, `srem` and `urem`. The first
    word is the op, the rest its flags."""
    var out = List[List[String]]()
    for d in division_ops():
        out.append([d[0]])
        if d[1]:
            out.append([d[0], "exact"])
    return out^


def spelled(s: List[String]) -> String:
    """The words of a spelling, joined by spaces."""
    var out = String()
    for i in range(len(s)):
        out += String(" " if i > 0 else "", s[i])
    return out^


def flags_of(s: List[String]) -> List[String]:
    """The flags of a spelling: its words after the op's name."""
    var out = List[String]()
    for i in range(1, len(s)):
        out.append(s[i])
    return out^


def widths() -> List[UInt32]:
    """The widths every op is tried at."""
    return [1, 7, 8, 16, 32, 33, 64, 128, 16_777_215]


def every_op_text(w: UInt32) -> String:
    """`@f(%a: iW, %b: iW) -> iW`: each op with each set of flags, of `%a` by
    `%b`, then `ret` of the last result."""
    var text = String(
        "func @f(%a: i", w, ", %b: i", w, ") -> i", w, " {\n^entry:\n"
    )
    var ops = spellings()
    for n in range(len(ops)):
        text += String(
            "  %r", n, ": i", w, " = ", spelled(ops[n]), " %a, %b @0\n"
        )
    text += String("  ret %r", len(ops) - 1, " @0\n}\n")
    return one_func(text)


def every_op_built(w: UInt32) -> Module:
    """The module of `every_op_text`, made with the builder."""
    var t = int_type(w)
    var b = Block("entry")
    var ops = spellings()
    for n in range(len(ops)):
        var o = Op(ops[n][0], LocRef(0))
        for f in flags_of(ops[n]):
            o = o^.attr(Attr.word(f))
        b = b^.op(o^.operand("a").operand("b").result(String("r", n), t.copy()))
    b = b^.op(Op("ret", LocRef(0)).operand(String("r", len(ops) - 1)))
    var f = Func("f").param("a", t.copy()).param("b", t.copy()).result(t^)
    var m = Module()
    _ = m.locs.push(Location.unknown())
    return m^.func(f^.block(b^))


def test_every_op_and_flag_parses_verifies_and_prints_at_any_width() raises:
    var reg = core_registry()
    for w in widths():
        var text = every_op_text(w)
        var m = parse_ok(text)
        assert_no_diagnostics(verify(m, reg), String("i", w))
        assert_equal(print_module(m), text, String("i", w))
        assert_true(every_op_built(w) == m, String("i", w))


def test_a_division_that_is_ub_when_it_runs_is_valid() raises:
    # A zero divisor and the signed minimum by -1 are UB when they run,
    # and a broken `exact` gives poison: none of them is an error.
    var reg = core_registry()
    var cases: List[Tuple[UInt32, String, String]] = [
        (UInt32(1), String("true"), String("false")),
        (UInt32(1), String("true"), String("true")),
        (UInt32(8), String("5"), String("0")),
        (UInt32(8), String("-128"), String("-1")),
        (UInt32(8), String("7"), String("2")),
        (UInt32(64), String("-9223372036854775808"), String("-1")),
    ]
    for c in cases:
        var w = c[0]
        for s in spellings():
            var text = one_func(
                String(
                    "func @f() -> i",
                    w,
                    " {\n^entry:\n  %a: i",
                    w,
                    " = const ",
                    c[1],
                    " @0\n  %b: i",
                    w,
                    " = const ",
                    c[2],
                    " @0\n  %r: i",
                    w,
                    " = ",
                    spelled(s),
                    " %a, %b @0\n  ret %r @0\n}\n",
                )
            )
            var m = parse_ok(text)
            assert_no_diagnostics(verify(m, reg), text)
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
    for s in spellings():
        var op = spelled(s)
        ref name = s[0]
        rejected_at_name(String("%r: i32 = ", op, " %a, %b"), name, types)
        rejected_at_name(String("%r: i64 = ", op, " %a, %a"), name, types)
        rejected_at_name(String("%r: i64 = ", op, " %b, %a"), name, types)
        rejected_at_name(String("%r: i32 = ", op, " %a"), name, types)
        rejected_at_name(String("%r: i32 = ", op, " %a, %a, %a"), name, types)
        rejected_at_name(String(op, " %a, %a"), name, types)
        rejected_at_name(
            String("%r: i32, %s: i32 = ", op, " %a, %a"), name, types
        )
        rejected_at_name(String("%r: ptr = ", op, " %p, %p"), name, types)


def test_exact_is_a_flag_of_sdiv_and_udiv_only_and_comes_once() raises:
    var exact_cases: List[Tuple[String, String]] = [
        (String("exact exact"), String("exact more than once")),
        (String("exact exact exact"), String("exact more than once")),
        (String("nuw"), String("flag is exact, not nuw")),
        (String("nsw"), String("flag is exact, not nsw")),
        (String("exact nsw"), String("flag is exact, not nsw")),
        (String("nuw exact"), String("flag is exact, not nuw")),
        (String("1"), String("attributes are its flag exact")),
        (String('"exact"'), String("attributes are its flag exact")),
        (String("@exact"), String("attributes are its flag exact")),
        (String("exact()"), String("attributes are its flag exact")),
        (String("exact(1)"), String("attributes are its flag exact")),
    ]
    var divs: List[String] = ["sdiv", "udiv"]
    for op in divs:
        for c in exact_cases:
            rejected_at_name(
                String("%r: i32 = ", op, " ", c[0], " %a, %a"), op, c[1]
            )
    var rem_attrs: List[String] = [
        "exact",
        "exact exact",
        "nuw",
        "nsw",
        "1",
        '"exact"',
        "@x",
        "exact()",
    ]
    var rems: List[String] = ["srem", "urem"]
    for op in rems:
        for attrs in rem_attrs:
            var line = String("%r: i32 = ", op, " ", attrs, " %a, %a")
            rejected_at_name(line, op, "takes no attributes")
    var reg = core_registry()
    var parses: List[Tuple[String, Bool]] = [
        (String("%r: i32 = sdiv %a, %a"), True),
        (String("%r: i32 = sdiv exact %a, %a"), True),
        (String("%r: i32 = udiv exact %a, %a"), True),
        (String("%r: i32 = srem exact %a, %a"), False),
        (String("%r: i32 = urem exact %a, %a"), False),
        (String("%r: i32 = add exact %a, %a"), False),
    ]
    for c in parses:
        var text = with_op(c[0])
        var parsed: Optional[Module] = None
        var why = String()
        try:
            parsed = parse(text, reg)
        except e:
            why = String(e)
        assert_equal(Bool(parsed), c[1], String(c[0], ": ", why))
        if parsed:
            assert_equal(print_module(parsed.value()), text)


def test_the_verifier_rejects_ill_typed_divisions_that_a_builder_made() raises:
    """The uses that the parser rejects above, made with the builder."""
    var i32 = int_type(32)
    var i64 = int_type(64)
    var ptr = Type.word("ptr")
    var types = "takes two operands of one integer type"
    for s in spellings():
        ref op = s[0]
        var attrs = words(flags_of(s))
        var ok = built(op, attrs, ["a", "c"], [i32.copy()])
        assert_no_diagnostics(verify_op(ok^), spelled(s))
        rejected_at_op(built(op, attrs, ["a", "b"], [i32.copy()]), types)
        rejected_at_op(built(op, attrs, ["a", "c"], [i64.copy()]), types)
        rejected_at_op(built(op, attrs, ["b", "a"], [i64.copy()]), types)
        rejected_at_op(built(op, attrs, ["a"], [i32.copy()]), types)
        rejected_at_op(built(op, attrs, ["a", "a", "a"], [i32.copy()]), types)
        rejected_at_op(built(op, attrs, ["a", "c"], List[Type]()), types)
        rejected_at_op(
            built(op, attrs, ["a", "a"], [i32.copy(), i32.copy()]), types
        )
        rejected_at_op(built(op, attrs, ["p", "p"], [ptr.copy()]), types)
    var flag = "its flag exact"
    var divs: List[String] = ["sdiv", "udiv"]
    for op in divs:
        var cases: List[Tuple[List[Attr], String]] = [
            (words(["exact", "exact"]), String("exact more than once")),
            (words(["nsw"]), String("flag is exact, not nsw")),
            (words(["exact", "nuw"]), String("flag is exact, not nuw")),
            (List[Attr]([Attr.int(1)]), String(flag)),
            (List[Attr]([Attr.string("exact")]), String(flag)),
            (List[Attr]([Attr.sym("exact")]), String(flag)),
            (List[Attr]([Attr.app("exact", List[Attr]())]), String(flag)),
        ]
        for c in cases:
            var o = built(op, c[0], ["a", "a"], [i32.copy()])
            rejected_at_op(o^, c[1])
    var rems: List[String] = ["srem", "urem"]
    for op in rems:
        var attr_sets: List[List[Attr]] = [
            words(["exact"]),
            words(["nuw"]),
            [Attr.int(0)],
            [Attr.app("exact", List[Attr]())],
        ]
        for attrs in attr_sets:
            var o = built(op, attrs, ["a", "a"], [i32.copy()])
            rejected_at_op(o^, String(op, " takes no attributes"))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
