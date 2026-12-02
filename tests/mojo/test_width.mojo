"""The width changes `zext`, `sext` and `trunc` (pmatos/funk#17), through the builder,
the verifier, the parser and the printer (`decodeCast` in
`lean/Koan/Core/Text.lean`, `Op.Valid` in `lean/Koan/Core/Validation.lean`).
A use that does not decode, such as an attribute on `zext`, is a parse
error at the op's name in text (ADR-2026-10-29-2014). A width change that
decodes but does not strictly widen, or strictly narrow, is a validation
error at the op and its location, in text and in IR that a builder made.
The port of funk's `crates/funk-ir/tests/width.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.dialects.core.width import width_changes
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.text.errors import TextPos
from monk_ir.text.printer import print_module
from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.module import verify
from common import one_func, parse_err, parse_ok
from common_op_verify import L, built, verify_in
from diag_checks import assert_no_diagnostics, shown


def widths() -> List[UInt32]:
    """The widths every op is tried at."""
    return [1, 7, 8, 16, 32, 33, 64, 128, 16_777_215]


def allowed(op: String, m: UInt32, n: UInt32) -> Bool:
    """Whether `op` may change `iM` to `iN`: `zext` and `sext` strictly
    widen, and `trunc` strictly narrows."""
    if op == "trunc":
        return n < m
    return m < n


def changes(valid: Bool) -> List[Tuple[String, UInt32, UInt32]]:
    """Every width change between two of `widths`, the same width included,
    that validation admits if `valid` and rejects if not, as `(op, M, N)`."""
    var out = List[Tuple[String, UInt32, UInt32]]()
    for op in width_changes():
        for m in widths():
            for n in widths():
                if allowed(op, m, n) == valid:
                    out.append((op, m, n))
    return out^


def change_text(op: String, m: UInt32, n: UInt32) -> String:
    """`@OP_M_N(%a: iM) -> iN`, which changes `%a` to `iN` and returns it."""
    return String(
        "func @",
        op,
        "_",
        m,
        "_",
        n,
        "(%a: i",
        m,
        ") -> i",
        n,
        " {\n^entry:\n  %r: i",
        n,
        " = ",
        op,
        " %a @0\n  ret %r @0\n}\n",
    )


def change_built(op: String, m: UInt32, n: UInt32) -> Func:
    """The function of `change_text`, made with the builder."""
    var b = (
        Block("entry")
        .op(Op(op, LocRef(0)).operand("a").result("r", int_type(n)))
        .op(Op("ret", LocRef(0)).operand("r"))
    )
    return (
        Func(String(op, "_", m, "_", n))
        .param("a", int_type(m))
        .result(int_type(n))
        .block(b^)
    )


def test_every_valid_width_change_parses_verifies_and_prints() raises:
    var valid = changes(True)
    assert_equal(len(valid), 3 * 36)
    var funcs = String()
    for i in range(len(valid)):
        ref c = valid[i]
        funcs += String("\n" if i > 0 else "", change_text(c[0], c[1], c[2]))
    var text = one_func(funcs)
    var m = parse_ok(text)
    assert_no_diagnostics(verify(m, core_registry()), "valid changes")
    assert_equal(print_module(m), text)
    var b = Module()
    _ = b.locs.push(Location.unknown())
    for c in valid:
        b = b^.func(change_built(c[0], c[1], c[2]))
    assert_true(b == m)


def with_op(op: String) -> String:
    """`@f(%a: i32, %b: i64, %c: i8, %p: ptr) -> i32` with one op on line 3,
    then `ret %a`."""
    return one_func(
        String(
            "func @f(%a: i32, %b: i64, %c: i8, %p: ptr) -> i32 {\n^entry:\n  ",
            op,
            " @0\n  ret %a @0\n}\n",
        )
    )


def target(op: String) -> String:
    """The type that `op` may change `%a: i32` to: `i64` for `zext` and
    `sext`, `i8` for `trunc`."""
    if op == "trunc":
        return "i8"
    return "i64"


def test_ill_typed_width_changes_are_rejected_at_the_name() raises:
    var types = String(
        "takes one operand of an integer type and defines one value"
    )
    for op in width_changes():
        var t = target(op)
        var no_attrs = String(op, " takes no attributes")
        var cases: List[Tuple[String, String]] = [
            (String("%r: ", t, " = ", op, " %a, %a"), types),
            (String("%r: ", t, " = ", op), types),
            (String(op, " %a"), types),
            (String("%r: ", t, ", %s: ", t, " = ", op, " %a"), types),
            (String("%r: ptr = ", op, " %a"), types),
            (String("%r: ", t, " = ", op, " %p"), types),
            (String("%r: ", t, " = ", op, " nuw %a"), no_attrs),
            (String("%r: ", t, " = ", op, " nsw %a"), no_attrs),
            (String("%r: ", t, " = ", op, " exact %a"), no_attrs),
            (String("%r: ", t, " = ", op, " i64 %a"), no_attrs),
            (String("%r: ", t, " = ", op, " 1 %a"), no_attrs),
            (String("%r: ", t, " = ", op, ' "nsw" %a'), no_attrs),
            (String("%r: ", t, " = ", op, " @g %a"), no_attrs),
        ]
        for c in cases:
            ref line = c[0]
            ref needle = c[1]
            var e = parse_err(with_op(line))
            var col = 3
            var i = line.find(" = ")
            if i:
                col = i.value() + 6
            assert_true(e.pos == TextPos(3, col), String(line, ": ", e))
            assert_true(
                needle in e.reason, String(line, ": ", e, " lacks ", needle)
            )
            var head = String("op ", op, " does not decode")
            assert_true(e.reason.startswith(head), String(e))


def wrong_direction(op: String, m: UInt32, n: UInt32) -> String:
    """The validation error of `op` from `iM` to `iN`, where validation
    rejects it."""
    var rule: String
    if op == "trunc":
        rule = "strictly narrows, from iM to iN with N < M"
    else:
        rule = "strictly widens, from iM to iN with M < N"
    return String(op, " ", rule, ", not from i", m, " to i", n)


def one_at_op(ds: List[Diagnostic], index: Int, message: String) raises:
    """Asserts that `ds` is one diagnostic with `message`, at the op at index
    `index` of block `^entry` of `@f`, at the location reference `@5`."""
    assert_equal(len(ds), 1, String(message, ": ", shown(ds)))
    ref d = ds[0]
    assert_equal(d.message, message)
    assert_true(
        d.func == Optional(String("f"))
        and d.block == Optional(String("entry"))
        and d.op == Optional(index)
        and d.loc == Optional(L),
        String(d),
    )
    assert_equal(String(d), String("@f ^entry op ", index, " at @5: ", message))


def test_a_width_change_that_does_not_widen_or_narrow_parses_and_fails_validation() raises:
    var invalid = changes(False)
    assert_equal(len(invalid), 3 * 81 - 3 * 36)
    var reg = core_registry()
    for c in invalid:
        ref op = c[0]
        var m = c[1]
        var n = c[2]
        var text = String(
            "func @f(%a: i",
            m,
            ") -> i",
            n,
            " {\n^entry:\n  %r: i",
            n,
            " = ",
            op,
            (
                " %a @5\n  ret %r @0\n}\n\nlocs {\n  @0 = unknown\n  @5 ="
                ' name("here")\n}\n'
            ),
        )
        var parsed = parse_ok(text)
        assert_equal(print_module(parsed), text)
        one_at_op(verify(parsed, reg), 0, wrong_direction(op, m, n))


def verify_op(var op: Op) -> List[Diagnostic]:
    """The diagnostics of `@f(%a: i32, %b: i64, %c: i8, %p: ptr) -> i32`, whose
    entry block holds a constant `%k: i32`, `op` at index 1, and `ret %a`."""
    var params: List[Tuple[String, Type]] = [
        (String("a"), int_type(32)),
        (String("b"), int_type(64)),
        (String("c"), int_type(8)),
        (String("p"), ptr_type(0)),
    ]
    return verify_in(params, "k", op^)


def test_the_verifier_rejects_ill_typed_width_changes_that_a_builder_made() raises:
    """The uses that the parser rejects in
    `ill_typed_width_changes_are_rejected_at_the_name`, made with the
    builder: each a validation error at the op."""
    var ptr = Type.word("ptr")
    var none = List[Attr]()
    for op in width_changes():
        var t = Type.word(target(op))
        var ok = built(op, none, ["a"], [t.copy()])
        assert_no_diagnostics(verify_op(ok^), op)
        var types = String(
            "op ",
            op,
            " does not match its registration: ",
            op,
            " takes one operand of an integer type and defines one value of an",
            " integer type",
        )
        var cases: List[Tuple[List[String], List[Type]]] = [
            (List[String](["a", "a"]), List[Type]([t.copy()])),
            (List[String](), List[Type]([t.copy()])),
            (List[String](["a"]), List[Type]()),
            (List[String](["a"]), List[Type]([t.copy(), t.copy()])),
            (List[String](["a"]), List[Type]([ptr.copy()])),
            (List[String](["p"]), List[Type]([t.copy()])),
        ]
        for c in cases:
            var ds = verify_op(built(op, none, c[0], c[1]))
            assert_equal(len(ds), 1, String(op, ": ", shown(ds)))
            assert_true(ds[0].message.startswith(types), String(ds[0]))
            assert_true(
                ds[0].op == Optional(1) and ds[0].loc == Optional(L),
                String(ds[0]),
            )
        var no_attrs = String(
            "op ",
            op,
            " does not match its registration: ",
            op,
            " takes no attributes",
        )
        var attrs: List[Attr] = [
            Attr.word("nuw"),
            Attr.word("exact"),
            Attr.int(1),
            Attr.string("nsw"),
            Attr.sym("g"),
        ]
        for a in attrs:
            var ds = verify_op(built(op, [a.copy()], ["a"], [t.copy()]))
            one_at_op(ds, 1, no_attrs)


def test_the_verifier_rejects_width_changes_that_a_builder_made_in_the_wrong_direction() raises:
    var cases: List[Tuple[String, String, UInt32]] = [
        (String("zext"), String("a"), UInt32(32)),
        (String("sext"), String("a"), UInt32(32)),
        (String("trunc"), String("a"), UInt32(32)),
        (String("zext"), String("b"), UInt32(32)),
        (String("sext"), String("a"), UInt32(8)),
        (String("zext"), String("c"), UInt32(1)),
        (String("trunc"), String("c"), UInt32(32)),
        (String("trunc"), String("a"), UInt32(64)),
    ]
    for c in cases:
        ref op = c[0]
        ref operand = c[1]
        var to = c[2]
        var from_: UInt32
        if operand == "a":
            from_ = 32
        elif operand == "b":
            from_ = 64
        else:
            from_ = 8
        var o = built(op, List[Attr](), [operand], [int_type(to)])
        one_at_op(verify_op(o^), 1, wrong_direction(op, from_, to))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
