"""The rules of `call` (pmatos/funk#20) and how its text fails to decode.

`call @f` decodes at any types, so a call that does not match its callee
is a validation error: `call f ts rs` is valid when the module's symbol
table gives `@f` the type `⟨ts, rs⟩` (`Op.Valid` in
`lean/Koan/Core/Validation.lean`), and each symbol an op refers to must
name a function (`Func.OpValid` in `lean/Koan/Validation/Rules.lean`). A
callee that names no function breaks both, as in the spec. Each
diagnostic names the function, the block, the op's index and its
location reference.

A call without one symbol attribute does not decode, and a use of a
value that another function defines is undefined in the caller: both
are parse errors with a position (ADR-2026-10-29-2014).

The port of funk's `crates/funk-ir/tests/call_verify.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.text.errors import TextPos
from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.module import verify
from common import diagnostics, one_func, parse_err
from diag_checks import assert_diagnostics, assert_no_diagnostics, shown


def caller(op: String) -> String:
    """`@g(%a: i32, %b: i8) -> i32`, then `@f(%n: i32, %m: i8) -> i32` whose
    entry block holds `op` at `@1` and returns `%n`. The table has `@0` and
    `@1`."""
    return String(
        "func @g(%a: i32, %b: i8) -> i32 {\n^entry:\n  ret %a @0\n}\n\n",
        "func @f(%n: i32, %m: i8) -> i32 {\n^entry:\n  ",
        op,
        " @1\n  ret %n @0\n}\n\n",
        'locs {\n  @0 = unknown\n  @1 = "f.c":1:1 to 1:9\n}\n',
    )


def at_call(message: String) -> Diagnostic:
    """A diagnostic about the call, op 0 of `@f`'s entry block, at `@1`."""
    return Diagnostic(
        message,
        Optional(String("f")),
        Optional(String("entry")),
        Optional(0),
        Optional(LocRef(1)),
    )


def mismatched(op: String, passes: String, defines: String) raises:
    """Asserts that `@f` with the call `op` is rejected with exactly one
    diagnostic at the call: that the call passes `passes` and defines
    `defines`, and `@g` does not take and return them."""
    var why = String(
        "call @g passes ",
        passes,
        " and defines ",
        defines,
        ", but @g takes (i32, i8) and returns (i32)",
    )
    var text = caller(op)
    assert_diagnostics(diagnostics(text), [at_call(why)], String("\n", text))


def test_a_call_that_matches_its_callee_is_valid() raises:
    assert_no_diagnostics(
        diagnostics(caller("%r: i32 = call @g %n, %m")), "call @g"
    )


def test_a_call_of_an_unknown_symbol_breaks_two_rules() raises:
    var cases: List[Tuple[String, String, String, String]] = [
        (
            String("%r: i32 = call @h %n, %m"),
            String("@h"),
            String("(i32, i8)"),
            String("(i32)"),
        ),
        (String('call @"g "'), String('@"g "'), String("()"), String("()")),
        (
            String('%r: i8 = call @"" %m'),
            String('@""'),
            String("(i8)"),
            String("(i8)"),
        ),
        (String("call @G %n"), String("@G"), String("(i32)"), String("()")),
    ]
    for c in cases:
        ref sym = c[1]
        var rule = String(
            "call ",
            sym,
            " passes ",
            c[2],
            " and defines ",
            c[3],
            ", but no function is named ",
            sym,
        )
        var refers = String(
            "op call refers to ", sym, ", which names no function"
        )
        var text = caller(c[0])
        assert_diagnostics(
            diagnostics(text),
            [at_call(refers), at_call(rule)],
            String("\n", text),
        )


def test_a_call_passes_as_many_arguments_as_its_callee_takes() raises:
    mismatched("%r: i32 = call @g %n", "(i32)", "(i32)")
    mismatched("%r: i32 = call @g", "()", "(i32)")
    mismatched("%r: i32 = call @g %n, %m, %m", "(i32, i8, i8)", "(i32)")


def test_a_call_passes_the_types_its_callee_takes() raises:
    mismatched("%r: i32 = call @g %n, %n", "(i32, i32)", "(i32)")
    mismatched("%r: i32 = call @g %m, %n", "(i8, i32)", "(i32)")
    mismatched("%r: i32 = call @g %m, %m", "(i8, i8)", "(i32)")


def test_a_call_defines_as_many_values_as_its_callee_returns() raises:
    mismatched("call @g %n, %m", "(i32, i8)", "()")
    mismatched("%r: i32, %s: i32 = call @g %n, %m", "(i32, i8)", "(i32, i32)")


def test_a_call_defines_values_of_the_types_its_callee_returns() raises:
    mismatched("%r: i8 = call @g %n, %m", "(i32, i8)", "(i8)")
    mismatched("%r: i64 = call @g %n, %m", "(i32, i8)", "(i64)")


def test_a_recursive_call_matches_its_own_function() raises:
    var text = caller("%r: i32 = call @f %n, %m")
    assert_no_diagnostics(diagnostics(text), text)
    text = caller("%r: i32 = call @f %n")
    var why = (
        "call @f passes (i32) and defines (i32), but @f takes (i32, i8) and"
        " returns (i32)"
    )
    assert_diagnostics(diagnostics(text), [at_call(why)], text)


def test_a_symbol_names_the_first_function_with_it() raises:
    # Both validation and the spec's symbol table take the first function
    # of a symbol (`Module.symbols`); the second breaks the rule that
    # symbols are unique.
    var text = one_func(
        String(
            "func @g(%a: i8) -> i8 {\n^entry:\n  ret %a @0\n}\n\n",
            "func @g(%a: i32) -> i32 {\n^entry:\n  ret %a @0\n}\n\n",
            (
                "func @f(%x: i8) -> i8 {\n^entry:\n  %y: i8 = call @g %x @0\n "
                " ret %y @0\n}\n"
            ),
        )
    )
    var ds = diagnostics(text)
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(ds[0].message, "the symbol @g names more than one item")


def test_a_symbol_names_its_first_function_after_a_module() raises:
    # A nested module before a function of the same symbol does not hide
    # it: the spec's symbol table holds functions alone
    # (`SymbolTable.symbols`), so the call checks against @g.
    var text = one_func(
        String(
            "module @g() {\n}\n\n",
            "func @g(%a: i8) -> i8 {\n^entry:\n  ret %a @0\n}\n\n",
            (
                "func @f(%x: i8) -> i8 {\n^entry:\n  %y: i8 = call @g %x @0\n "
                " ret %y @0\n}\n"
            ),
        )
    )
    var ds = diagnostics(text)
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(ds[0].message, "the symbol @g names more than one item")


def built(var op: Op) -> Module:
    """A module of `@g() -> i32` and `@f(%n: i32) -> i32`, whose entry block
    holds `op` and then returns `%n`, built with the builder."""
    var i32 = int_type(32)
    var m = Module()
    var l = m.locs.push(Location.unknown())
    var g = (
        Func("g")
        .result(i32.copy())
        .block(
            Block("entry")
            .op(Op("const", l).attr(Attr.int(1)).result("c", i32.copy()))
            .op(Op("ret", l).operand("c"))
        )
    )
    var f = (
        Func("f")
        .param("n", i32.copy())
        .result(i32^)
        .block(Block("entry").op(op^).op(Op("ret", l).operand("n")))
    )
    return m^.func(g^).func(f^)


def call() -> Op:
    """A `call` that defines `%r: i32`, with no attribute yet."""
    return Op("call", LocRef(0)).result("r", int_type(32))


def does_not_decode(var op: Op, why: String) raises:
    """Asserts that the verifier rejects the call `op` in `built` with one
    diagnostic at the op, for a reason that starts with `why`."""
    var ds = verify(built(op^), core_registry())
    assert_equal(len(ds), 1, shown(ds))
    ref d = ds[0]
    assert_true(
        d.message.startswith(
            String("op call does not match its registration: ", why)
        ),
        String(d),
    )
    assert_true(
        d.func == Optional(String("f"))
        and d.block == Optional(String("entry"))
        and d.op == Optional(0)
        and d.loc == Optional(LocRef(0)),
        String(d),
    )


def test_the_verifier_rejects_a_built_call_that_does_not_decode() raises:
    does_not_decode(call(), "call takes one attribute, its callee's symbol")
    does_not_decode(call().attr(Attr.word("g")), "call takes one attribute")
    does_not_decode(call().attr(Attr.string("g")), "call takes one attribute")
    does_not_decode(
        call().attr(Attr.sym("g")).attr(Attr.sym("g")),
        "call takes one attribute",
    )


def test_the_verifier_rejects_a_built_call_that_does_not_match_its_callee() raises:
    var c = (
        Op("call", LocRef(0))
        .attr(Attr.sym("g"))
        .operand("n")
        .result("r", int_type(8))
    )
    var ds = verify(built(c^), core_registry())
    var why = (
        "call @g passes (i32) and defines (i8), but @g takes () and returns"
        " (i32)"
    )
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(ds[0].message, why)
    assert_true(
        ds[0].op == Optional(0) and ds[0].loc == Optional(LocRef(0)),
        String(ds[0]),
    )
    var ok = Op("call", LocRef(0)).attr(Attr.sym("g")).result("r", int_type(32))
    assert_no_diagnostics(verify(built(ok^), core_registry()), "call @g")


def rejected_at(op: String, at: String, needle: String) raises:
    """Asserts that the parser rejects `@f` with `op` at the position of the
    first occurrence of `at` in `op`, for a reason that holds `needle`."""
    var text = caller(op)
    var e = parse_err(text)
    var i = op.find(at)
    assert_true(Bool(i), "the op holds `at`")
    var col = 3 + i.value()
    assert_true(e.pos == TextPos(8, col), String(op, ": ", e))
    assert_true(needle in e.reason, String(op, ": ", e, " lacks ", needle))


def test_a_call_without_one_symbol_does_not_decode() raises:
    var why = (
        "op call does not decode: call takes one attribute, its callee's symbol"
    )
    var ops: List[String] = [
        "%r: i32 = call %n, %m",
        "call",
        "%r: i32 = call g %n, %m",
        '%r: i32 = call "g" %n, %m',
        "%r: i32 = call 7 %n, %m",
        "%r: i32 = call @g @g %n, %m",
        "%r: i32 = call @g nsw %n, %m",
        "%r: i32 = call g(@g) %n, %m",
    ]
    for op in ops:
        rejected_at(op, "call", why)


def test_a_call_of_another_function_s_value_does_not_decode() raises:
    # `%a` is `@g`'s parameter: in `@f` it is undefined, and functions are
    # isolated from above (ADR-2026-10-29-2011).
    var why = "value %a is not defined in @f"
    rejected_at("%r: i32 = call @g %a, %m", "%a", why)
    rejected_at("%r: i32 = call @g %n, %a", "%a", why)
    rejected_at("%r: i32 = add %a, %n", "%a", why)


def test_a_location_reference_is_never_a_callee() raises:
    # `@1` is always a location reference; the function named `1` is
    # `@"1"`.
    var e = parse_err(caller("%r: i32 = call @1 %n, %m"))
    assert_equal(e.pos.line, 8, String(e))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
