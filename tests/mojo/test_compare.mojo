"""Comparison and selection: `icmp` with each of its ten predicates and
`select` (pmatos/funk#16), through the builder, the verifier, the parser and the
printer (`Op.decode` in `lean/Koan/Core/Text.lean`). In text, a use that
does not decode is a parse error at the op's name (ADR-2026-10-29-2014);
in IR that a builder made, it is a validation error at the op and its
location. The port of funk's `crates/funk-ir/tests/compare.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.compare import predicates
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.text.errors import TextPos
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module
from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.module import verify
from common import one_func, parse_err, parse_ok
from common_op_verify import L, built, rejected_at, verify_in
from diag_checks import assert_no_diagnostics, shown


def widths() -> List[UInt32]:
    """The widths every op is tried at."""
    return [1, 7, 8, 16, 32, 33, 64, 128, 16_777_215]


def every_use_text(w: UInt32) -> String:
    """`@f(%c: i1, %a: iW, %b: iW) -> iW`: `icmp` of `%a` and `%b` with each
    predicate, `select` on `%c` and on each comparison, then `ret`."""
    var text = String(
        "func @f(%c: i1, %a: i", w, ", %b: i", w, ") -> i", w, " {\n^entry:\n"
    )
    var preds = predicates()
    for n in range(len(preds)):
        text += String("  %p", n, ": i1 = icmp ", preds[n], " %a, %b @0\n")
    text += String("  %s: i", w, " = select %c, %a, %b @0\n")
    for n in range(len(preds)):
        text += String("  %s", n, ": i", w, " = select %p", n, ", %b, %s @0\n")
    text += "  ret %s9 @0\n}\n"
    return one_func(text)


def select_op(c: String, x: String, y: String, var r: String, t: Type) -> Op:
    """`%r: t = select %c, %x, %y`, made with the builder."""
    return (
        Op("select", LocRef(0))
        .operand(c)
        .operand(x)
        .operand(y)
        .result(r^, t.copy())
    )


def every_use_built(w: UInt32) -> Module:
    """The module of `every_use_text`, made with the builder."""
    var t = int_type(w)
    var b = Block("entry")
    var preds = predicates()
    for n in range(len(preds)):
        b = b^.op(
            Op("icmp", LocRef(0))
            .attr(Attr.word(preds[n]))
            .operand("a")
            .operand("b")
            .result(String("p", n), int_type(1))
        )
    b = b^.op(select_op("c", "a", "b", "s", t))
    for n in range(len(preds)):
        b = b^.op(select_op(String("p", n), "b", "s", String("s", n), t))
    b = b^.op(Op("ret", LocRef(0)).operand("s9"))
    var f = (
        Func("f")
        .param("c", int_type(1))
        .param("a", t.copy())
        .param("b", t.copy())
        .result(t^)
    )
    var m = Module()
    _ = m.locs.push(Location.unknown())
    return m^.func(f^.block(b^))


def test_every_predicate_and_select_parse_verify_and_print_at_any_width() raises:
    var reg = core_registry()
    for w in widths():
        var text = every_use_text(w)
        var m = parse_ok(text)
        assert_no_diagnostics(verify(m, reg), String("i", w))
        assert_equal(print_module(m), text, String("i", w))
        assert_true(every_use_built(w) == m, String("i", w))


def with_op(op: String) -> String:
    """`@f(%a: i32, %b: i64, %p: ptr, %c: i1) -> i32` with one op on line 3,
    then `ret %a`."""
    return one_func(
        String(
            "func @f(%a: i32, %b: i64, %p: ptr, %c: i1) -> i32 {\n^entry:\n  ",
            op,
            " @0\n  ret %a @0\n}\n",
        )
    )


def rejected_at_name(op: String, head: String, needle: String) raises:
    """Asserts that the parser rejects `op` at its name, for a reason that
    starts with `head` and holds `needle`."""
    var e = parse_err(with_op(op))
    var col = 3
    var i = op.find(" = ")
    if i:
        col = i.value() + 6
    assert_true(e.pos == TextPos(3, col), String(op, ": ", e))
    assert_true(
        e.reason.startswith(head), String(op, ": ", e, " does not start ", head)
    )
    assert_true(needle in e.reason, String(op, ": ", e, " lacks ", needle))


comptime ICMP = "op icmp does not decode"
"""The head of a parse error of `icmp`."""
comptime SELECT = "op select does not decode"
"""The head of a parse error of `select`."""
comptime ICMP_TYPES = (
    "takes two operands of one integer type and defines one i1"
)
"""Why an ill-typed `icmp` is rejected."""
comptime SELECT_TYPES = (
    "takes an i1 condition and two operands of one integer type"
)
"""Why an ill-typed `select` is rejected."""


def test_ill_typed_comparisons_are_rejected_at_the_name() raises:
    for p in predicates():
        var lines: List[String] = [
            String("%r: i1 = icmp ", p, " %a, %b"),
            String("%r: i1 = icmp ", p, " %b, %a"),
            String("%r: i1 = icmp ", p, " %c, %a"),
            String("%r: i32 = icmp ", p, " %a, %a"),
            String("%r: i64 = icmp ", p, " %b, %b"),
            String("%r: ptr = icmp ", p, " %a, %a"),
            String("%r: i1 = icmp ", p, " %a"),
            String("%r: i1 = icmp ", p),
            String("%r: i1 = icmp ", p, " %a, %a, %a"),
            String("icmp ", p, " %a, %a"),
            String("%r: i1, %s: i1 = icmp ", p, " %a, %a"),
            String("%r: i1 = icmp ", p, " %p, %p"),
            String("%r: i1 = icmp ", p, " %a, %p"),
        ]
        for line in lines:
            rejected_at_name(line, ICMP, ICMP_TYPES)


def test_icmp_has_one_predicate_of_ten_spelled_as_llvm_spells_them() raises:
    var cases: List[Tuple[String, String]] = [
        (String(""), String("its predicate, and has none")),
        (String("slt slt"), String("its predicate, not 2")),
        (String("slt sgt"), String("its predicate, not 2")),
        (String("eq ne uge"), String("its predicate, not 3")),
        (String("slt nsw"), String("its predicate, not 2")),
        (String("nuw ult"), String("its predicate, not 2")),
        (String("lt"), String("not lt")),
        (String("SLT"), String("not SLT")),
        (String("Eq"), String("not Eq")),
        (String("oeq"), String("not oeq")),
        (String("true"), String("not true")),
        (String("nsw"), String("not nsw")),
        (String("exact"), String("not exact")),
        (String("1"), String("attribute is its predicate, not 1")),
        (String('"slt"'), String("attribute is its predicate")),
        (String("@slt"), String("attribute is its predicate")),
        (String("slt()"), String("attribute is its predicate")),
        (String("slt(1)"), String("attribute is its predicate")),
    ]
    for c in cases:
        rejected_at_name(String("%r: i1 = icmp ", c[0], " %a, %a"), ICMP, c[1])
    # `icmp.slt` is the spelling before the predicate became an attribute.
    # It names no op, so it does not decode either.
    for p in predicates():
        var op = String("icmp.", p)
        var why = String("unknown op ", op)
        rejected_at_name(String("%r: i1 = ", op, " %a, %a"), why, why)
    var reg = core_registry()
    for p in predicates():
        var text = with_op(String("%r: i1 = icmp ", p, " %a, %a"))
        assert_equal(print_module(parse(text, reg)), text)


def test_ill_typed_selects_are_rejected_at_the_name() raises:
    var lines: List[String] = [
        "%r: i32 = select %a, %a, %a",
        "%r: i64 = select %b, %b, %b",
        "%r: i32 = select %c, %a, %b",
        "%r: i64 = select %c, %a, %b",
        "%r: i64 = select %c, %b, %a",
        "%r: i64 = select %c, %a, %a",
        "%r: i1 = select %c, %a, %a",
        "%r: i32 = select %p, %a, %a",
        "%r: ptr = select %c, %p, %p",
        "%r: i32 = select %c, %a",
        "%r: i32 = select %a, %a",
        "%r: i32 = select %c",
        "%r: i32 = select",
        "%r: i32 = select %c, %c, %a, %a",
        "select %c, %a, %a",
        "%r: i32, %s: i32 = select %c, %a, %a",
    ]
    for line in lines:
        rejected_at_name(line, SELECT, SELECT_TYPES)
    var attr_texts: List[String] = [
        "nsw",
        "slt",
        "exact",
        "true",
        "1",
        '"x"',
        "@x",
        "nuw nsw",
        "slt()",
    ]
    for attrs in attr_texts:
        var line = String("%r: i32 = select ", attrs, " %c, %a, %a")
        rejected_at_name(line, SELECT, "select takes no attributes")
    var text = with_op("%r: i1 = select %c, %c, %c")
    assert_equal(print_module(parse_ok(text)), text)


def verify_op(var op: Op) -> List[Diagnostic]:
    """The diagnostics of `@f(%a: i32, %b: i64, %p: ptr, %c: i1) -> i32`,
    whose entry block holds a constant `%k: i32`, `op` at index 1, and
    `ret %a`."""
    var params: List[Tuple[String, Type]] = [
        (String("a"), int_type(32)),
        (String("b"), int_type(64)),
        (String("p"), ptr_type(0)),
        (String("c"), int_type(1)),
    ]
    return verify_in(params, "k", op^)


def rejected_at_op(var op: Op, head: String, needle: String) raises:
    """Asserts that the verifier rejects `op` with one diagnostic at the op and
    its location, which starts with `head` and holds `needle`."""
    rejected_at(verify_op(op^), head, needle)


comptime ICMP_BUILT = "op icmp does not match its registration"
"""The head of a validation error of a built `icmp`."""
comptime SELECT_BUILT = "op select does not match its registration"
"""The head of a validation error of a built `select`."""


def one(t: Type) -> List[Type]:
    """The one type `t`, as a list."""
    return [t.copy()]


def test_the_verifier_rejects_ill_typed_comparisons_that_a_builder_made() raises:
    """The comparisons that the parser rejects above, made with the builder."""
    var i1 = int_type(1)
    var i32 = int_type(32)
    var i64 = int_type(64)
    var ptr = Type.word("ptr")
    for p in predicates():
        var pred: List[Attr] = [Attr.word(p)]
        assert_no_diagnostics(
            verify_op(built("icmp", pred, ["a", "k"], one(i1))), p
        )
        var cases: List[Tuple[List[String], List[Type]]] = [
            (List[String](["a", "b"]), one(i1)),
            (List[String](["c", "a"]), one(i1)),
            (List[String](["a", "k"]), one(i32)),
            (List[String](["b", "b"]), one(i64)),
            (List[String](["a", "a"]), one(ptr)),
            (List[String](["a"]), one(i1)),
            (List[String](), one(i1)),
            (List[String](["a", "a", "a"]), one(i1)),
            (List[String](["a", "a"]), List[Type]()),
            (List[String](["a", "a"]), List[Type]([i1.copy(), i1.copy()])),
            (List[String](["p", "p"]), one(i1)),
        ]
        for c in cases:
            rejected_at_op(
                built("icmp", pred, c[0], c[1]), ICMP_BUILT, ICMP_TYPES
            )
    var attr_cases: List[Tuple[List[Attr], String]] = [
        (List[Attr](), String("and has none")),
        (List[Attr]([Attr.word("slt"), Attr.word("slt")]), String("not 2")),
        (List[Attr]([Attr.word("slt"), Attr.word("nsw")]), String("not 2")),
        (List[Attr]([Attr.word("lt")]), String("not lt")),
        (List[Attr]([Attr.word("SLT")]), String("not SLT")),
        (
            List[Attr]([Attr.int(1)]),
            String("attribute is its predicate, not 1"),
        ),
        (
            List[Attr]([Attr.string("slt")]),
            String("attribute is its predicate"),
        ),
        (List[Attr]([Attr.sym("slt")]), String("attribute is its predicate")),
        (
            List[Attr]([Attr.app("slt", List[Attr]())]),
            String("attribute is its predicate"),
        ),
    ]
    for c in attr_cases:
        var o = built("icmp", c[0], ["a", "a"], one(i1))
        rejected_at_op(o^, ICMP_BUILT, c[1])
    # The old name is a word of a dialect named `icmp`, which the module's
    # dialect set does not name either.
    var ds = verify_op(built("icmp.slt", List[Attr](), ["a", "a"], one(i1)))
    var outside = String(
        "the function writes a word of the dialect icmp, which the module's",
        " dialect set does not name",
    )
    assert_true(len(ds) > 0, shown(ds))
    assert_equal(ds.pop().message, outside)
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(ds[0].message, "op icmp.slt is not registered")
    assert_true(
        ds[0].op == Optional(1) and ds[0].loc == Optional(L), String(ds[0])
    )


def test_the_verifier_rejects_ill_typed_selects_that_a_builder_made() raises:
    """The selects that the parser rejects above, made with the builder."""
    var i1 = int_type(1)
    var i32 = int_type(32)
    var i64 = int_type(64)
    var ptr = Type.word("ptr")
    var none = List[Attr]()
    var ok = built("select", none, ["c", "a", "k"], one(i32))
    assert_no_diagnostics(verify_op(ok^), "select")
    var cases: List[Tuple[List[String], List[Type]]] = [
        (List[String](["a", "a", "a"]), one(i32)),
        (List[String](["k", "a", "k"]), one(i32)),
        (List[String](["c", "a", "b"]), one(i32)),
        (List[String](["c", "a", "b"]), one(i64)),
        (List[String](["c", "a", "a"]), one(i64)),
        (List[String](["c", "a", "a"]), one(i1)),
        (List[String](["p", "a", "a"]), one(i32)),
        (List[String](["c", "p", "p"]), one(ptr)),
        (List[String](["c", "a"]), one(i32)),
        (List[String](["c"]), one(i32)),
        (List[String](), one(i32)),
        (List[String](["c", "c", "a", "a"]), one(i32)),
        (List[String](["c", "a", "a"]), List[Type]()),
        (List[String](["c", "a", "a"]), List[Type]([i32.copy(), i32.copy()])),
    ]
    for c in cases:
        var o = built("select", none, c[0], c[1])
        rejected_at_op(o^, SELECT_BUILT, SELECT_TYPES)
    var attrs: List[Attr] = [
        Attr.word("nsw"),
        Attr.word("slt"),
        Attr.int(0),
        Attr.app("x", List[Attr]()),
    ]
    for a in attrs:
        var o = built("select", [a.copy()], ["c", "a", "a"], one(i32))
        rejected_at_op(o^, SELECT_BUILT, "select takes no attributes")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
