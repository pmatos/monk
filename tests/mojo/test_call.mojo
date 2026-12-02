"""`call` (pmatos/funk#20): a call by symbol to any function of the module, the caller
itself and mutual recursion included, with any number of arguments and
results, none included (ADR-2026-10-29-2008). It goes through the core
dialect's registry: the parser, the printer, the builder and the verifier
have no code of their own for it (ADR-2026-10-30-1146). The port of funk's
`crates/funk-ir/tests/call.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type
from monk_ir.generate.draw import ROUND_TRIP_MODULES
from monk_ir.generate.rng import Rng
from monk_ir.generate.valid import module
from monk_ir.ir.attr import SYM, Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.ir.names import is_word
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from common import one_func, parse_ok
from generated import funcs, top_ops


def valid(text: String) raises -> Module:
    """Asserts that `text` parses, is valid and prints as itself."""
    var m = parse_ok(text)
    assert_equal(len(verify(m, core_registry())), 0, String("\n", text))
    assert_equal(print_module(m), text)
    return m^


def fact_text(w: UInt32) -> String:
    """Recursive factorial at `iW`, and `@twice`, which calls it twice."""
    var one = "true" if w == 1 else "1"
    var zero = "false" if w == 1 else "0"
    var t = String("i", w)
    return one_func(
        String(
            "func @fact(%n: ",
            t,
            ") -> ",
            t,
            " {\n",
            "^entry:\n",
            "  %zero: ",
            t,
            " = const ",
            zero,
            " @0\n",
            "  %more: i1 = icmp sgt %n, %zero @0\n",
            "  cond_br %more, ^rec, ^base @0\n",
            "^rec:\n",
            "  %one: ",
            t,
            " = const ",
            one,
            " @0\n",
            "  %m: ",
            t,
            " = sub %n, %one @0\n",
            "  %f: ",
            t,
            " = call @fact %m @0\n",
            "  %p: ",
            t,
            " = mul %n, %f @0\n",
            "  ret %p @0\n",
            "^base:\n",
            "  %b: ",
            t,
            " = const ",
            one,
            " @0\n",
            "  ret %b @0\n",
            "}\n",
            "\n",
            "func @twice(%n: ",
            t,
            ") -> ",
            t,
            " {\n",
            "^entry:\n",
            "  %a: ",
            t,
            " = call @fact %n @0\n",
            "  %b: ",
            t,
            " = call @fact %a @0\n",
            "  ret %b @0\n",
            "}\n",
        )
    )


def fact_call(l: LocRef, arg: String, r: String, w: UInt32) -> Op:
    """`%r = call @fact %arg` at `iW`."""
    return (
        Op("call", l).attr(Attr.sym("fact")).operand(arg).result(r, int_type(w))
    )


def fact_built(w: UInt32) -> Module:
    """The same module as `fact_text`, built with the builder."""
    var t = int_type(w)
    var one: Attr
    var zero: Attr
    if w == 1:
        one = Attr.word("true")
        zero = Attr.word("false")
    else:
        one = Attr.int(1)
        zero = Attr.int(0)
    var m = Module()
    var l = m.locs.push(Location.unknown())
    var fact = (
        Func("fact")
        .param("n", t.copy())
        .result(t.copy())
        .block(
            Block("entry")
            .op(Op("const", l).attr(zero^).result("zero", t.copy()))
            .op(
                Op("icmp", l)
                .attr(Attr.word("sgt"))
                .operand("n")
                .operand("zero")
                .result("more", int_type(1))
            )
            .op(
                Op("cond_br", l)
                .operand("more")
                .succ("rec", List[String]())
                .succ("base", List[String]())
            )
        )
        .block(
            Block("rec")
            .op(Op("const", l).attr(one.copy()).result("one", t.copy()))
            .op(Op("sub", l).operand("n").operand("one").result("m", t.copy()))
            .op(fact_call(l, "m", "f", w))
            .op(Op("mul", l).operand("n").operand("f").result("p", t.copy()))
            .op(Op("ret", l).operand("p"))
        )
        .block(
            Block("base")
            .op(Op("const", l).attr(one^).result("b", t.copy()))
            .op(Op("ret", l).operand("b"))
        )
    )
    var twice = (
        Func("twice")
        .param("n", t.copy())
        .result(t.copy())
        .block(
            Block("entry")
            .op(fact_call(l, "n", "a", w))
            .op(fact_call(l, "a", "b", w))
            .op(Op("ret", l).operand("b"))
        )
    )
    return m^.func(fact^).func(twice^)


def test_a_function_calls_itself_at_any_width() raises:
    var widths: List[UInt32] = [1, 7, 8, 16, 32, 33, 64, 128, 16_777_215]
    for w in widths:
        var m = valid(fact_text(w))
        assert_true(m == fact_built(w), String("i", w))


def test_functions_call_each_other_before_and_after_their_definitions() raises:
    _ = valid(
        one_func(
            """func @even(%n: i8) -> i1 {
^entry:
  %zero: i8 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^yes, ^no @0
^yes:
  %t: i1 = const true @0
  ret %t @0
^no:
  %one: i8 = const 1 @0
  %m: i8 = sub %n, %one @0
  %r: i1 = call @odd %m @0
  ret %r @0
}

func @odd(%n: i8) -> i1 {
^entry:
  %zero: i8 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^yes, ^no @0
^yes:
  %f: i1 = const false @0
  ret %f @0
^no:
  %one: i8 = const 1 @0
  %m: i8 = sub %n, %one @0
  %r: i1 = call @even %m @0
  ret %r @0
}
"""
        )
    )


def test_a_call_has_any_number_of_arguments_and_results() raises:
    _ = valid(
        one_func(
            """func @none() {
^entry:
  ret @0
}

func @swap(%a: i8, %b: i64) -> i64, i8 {
^entry:
  ret %b, %a @0
}

func @many(%a: i1, %b: i8, %c: i16, %d: i32, %e: i64, %f: i7, %g: i33, %h: i128) -> i1 {
^entry:
  ret %a @0
}

func @main(%x: i8, %y: i64) -> i8, i64, i1 {
^entry:
  call @none @0
  %p: i64, %q: i8 = call @swap %x, %y @0
  %r: i64, %s: i8 = call @swap %q, %p @0
  %t: i1 = const true @0
  %u: i16 = sext %x @0
  %v: i32 = zext %x @0
  %w: i7 = trunc %x @0
  %z: i33 = sext %x @0
  %h: i128 = zext %y @0
  %k: i1 = call @many %t, %x, %u, %v, %y, %w, %z, %h @0
  %x2: i8, %y2: i64, %k2: i1 = call @main %s, %r @0
  ret %x2, %y2, %k @0
}
"""
        )
    )


def test_a_symbol_that_is_not_a_word_is_quoted() raises:
    _ = valid(
        one_func(
            """func @"1"(%x: i32) -> i32 {
^entry:
  ret %x @0
}

func @"a b"() {
^entry:
  ret @0
}

func @_end(%x: i32) -> i32 {
^entry:
  call @"a b" @0
  %y: i32 = call @"1" %x @0
  %z: i32 = call @_end %y @0
  ret %z @0
}
"""
        )
    )


def test_the_spec_s_example_module_is_valid() raises:
    # `lean/Koan/Text/Example.lean`: `@sum10` calls `@sum`.
    _ = valid(
        """func @sum(%n: i32) -> i32 {
^entry:
  %zero: i32 = const 0 @1
  br ^loop(%zero, %zero) @1
^loop(%i: i32, %acc: i32):
  %done: i1 = icmp sge %i, %n @2
  cond_br %done, ^exit(%acc), ^body @2
^body:
  %acc1: i32 = add nsw %acc, %i @3
  %one: i32 = const 1 @3
  %i1: i32 = add nsw %i, %one @3
  br ^loop(%i1, %acc1) @3
^exit(%r: i32):
  ret %r @4
}

func @sum10() -> i32 {
^entry:
  %ten: i32 = const 10 @5
  %s: i32 = call @sum %ten @6
  ret %s @0
}

locs {
  @0 = unknown
  @1 = "sum.c":2:3 to 2:15
  @2 = "sum.c":3:10 to 3:16
  @3 = "sum.c":4:5 to 4:17
  @4 = "sum.c":6:3 to 6:14
  @5 = "main.c":2:19 to 2:21
  @6 = "main.c":2:15 to 2:22
}
"""
    )


def test_the_generator_makes_recursive_calls_with_any_number_of_results() raises:
    """The calls that the generator makes, each at least five times: a call
    of the caller itself, of a function before it and of one after it,
    calls with no argument, with two or more, with no result, one result
    and two or more, a call of a function whose name the text quotes, and a
    module in which two functions call each other."""
    var seen = List[Int](length=10, fill=0)
    for seed in range(Int(ROUND_TRIP_MODULES)):
        var rng = Rng(UInt64(seed))
        var m = module(rng)
        var fs = funcs(m)
        var edges = List[Tuple[Int, Int]]()
        for k in range(len(fs)):
            for op in top_ops(fs[k]):
                if len(op.attrs) != 1 or op.attrs[0].kind() != SYM:
                    continue
                assert_equal(op.name, "call")
                var g = op.attrs[0].text()
                var at = -1
                for i in range(len(fs)):
                    if fs[i].name == g:
                        at = i
                        break
                assert_true(at >= 0, "a function")
                var known = False
                for e in edges:
                    if e[0] == k and e[1] == at:
                        known = True
                if not known:
                    edges.append((k, at))
                seen[0] += Int(at == k)
                seen[1] += Int(at < k)
                seen[2] += Int(at > k)
                seen[3] += Int(len(op.operands) == 0)
                seen[4] += Int(len(op.operands) >= 2)
                seen[5] += Int(len(op.results) == 0)
                seen[6] += Int(len(op.results) == 1)
                seen[7] += Int(len(op.results) >= 2)
                seen[8] += Int(not is_word(g))
        var mutual = False
        for a in edges:
            if a[0] == a[1]:
                continue
            for b in edges:
                if b[0] == a[1] and b[1] == a[0]:
                    mutual = True
        seen[9] += Int(mutual)
    for i in range(len(seen)):
        assert_true(seen[i] >= 5, String("seen[", i, "] = ", seen[i]))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
