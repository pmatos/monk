"""The rules of `tail_call` and `tail_call_indirect` (#54,
ADR-2026-11-09-1553), as `lean/KoanTest/TailCalls.lean` checks them in the
spec.

A direct tail call names a function of the module, never a declaration,
passes its parameter types and returns the caller's result types. Each
module that validation rejects has an accepted neighbour. The indirect
form's attribute spells the types of its operands after a pointer of
memory zero, or its text does not decode. Both end their block and print
as they parse. The x86-64 backend reports each tail call as an op it
cannot lower yet."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.text.printer import print_module
from common import diagnostics, parse_err, parse_ok, rejects
from diag_checks import assert_no_diagnostics, shown
from monk_x86_64.program import compile


def tail_to(term: String, result: String = "i64") -> String:
    """A module of `@sum`, `@wide`, the declaration `@ext` and `@f`, whose
    entry block defines `%z` and ends with `term`."""
    return String(
        "extern @ext(%a: i64, %b: i64) -> i64 {\n}\n\n",
        "func @sum(%n: i64, %acc: i64) -> i64 {\n^entry:\n  ret %acc @0\n}\n\n",
        "func @wide(%a: i64, %b: i64) -> i32 {\n^entry:\n",
        "  %c: i32 = const 1 @0\n  ret %c @0\n}\n\n",
        "func @f(%n: i64, %x: i32) -> ",
        result,
        " {\n^entry:\n  %z: i64 = const 0 @0\n  ",
        term,
        " @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )


def valid(text: String) raises:
    assert_no_diagnostics(diagnostics(text), text)


def test_a_tail_call_to_a_function_of_the_callers_results_is_valid() raises:
    valid(tail_to("tail_call @sum %n, %z"))
    valid(tail_to("tail_call @wide %n, %z", "i32"))
    valid(tail_to("tail_call @f %n, %x"))


def test_a_tail_call_names_a_function_of_the_module() raises:
    _ = rejects(
        tail_to("tail_call @ext %n, %z"),
        (
            "tail_call @ext names an external declaration: a tail call's"
            " callee is a function of the module"
        ),
    )
    _ = rejects(
        tail_to("tail_call @none %n, %z"), "but no function is named @none"
    )


def test_a_tail_call_returns_the_callers_result_types() raises:
    _ = rejects(
        tail_to("tail_call @wide %n, %z"),
        (
            "tail_call @wide passes (i64, i64) from a function that returns"
            " (i64), but @wide takes (i64, i64) and returns (i32)"
        ),
    )
    _ = rejects(
        tail_to("tail_call @sum %n, %z", "i32"),
        "from a function that returns (i32), but @sum",
    )


def test_a_tail_call_passes_its_callees_parameter_types() raises:
    _ = rejects(tail_to("tail_call @sum %n, %x"), "passes (i64, i32)")
    _ = rejects(tail_to("tail_call @sum %n"), "passes (i64) from")


def test_an_indirect_tail_call_states_its_parameters() raises:
    var call = "tail_call_indirect params(i64, i64) %p, %n, %z"
    valid(tail_to(String("%p: ptr = funcaddr @sum @0\n  ", call)))
    _ = parse_err(
        tail_to(
            "%p: ptr = funcaddr @sum @0\n  tail_call_indirect params(i64,"
            " i32) %p, %n, %z"
        )
    )
    _ = parse_err(tail_to("tail_call_indirect params(i64) %n, %z"))
    _ = parse_err(
        tail_to(
            "%p: ptr = funcaddr @sum @0\n  tail_call_indirect params(i64,"
            " i64) results(i64) %p, %n, %z"
        )
    )


def test_a_tail_call_ends_its_block() raises:
    _ = rejects(tail_to("tail_call @sum %n, %z @0\n  ret %z"), "tail_call")
    valid(tail_to("ret %z"))


def test_a_tail_call_binds_nothing() raises:
    _ = parse_err(tail_to("%r: i64 = tail_call @sum %n, %z"))


def test_tail_calls_print_as_they_parse() raises:
    var texts: List[String] = [
        tail_to("tail_call @sum %n, %z"),
        tail_to(
            "%p: ptr = funcaddr @sum @0\n  tail_call_indirect params(i64,"
            " i64) %p, %n, %z"
        ),
    ]
    for t in texts:
        assert_equal(print_module(parse_ok(t)), t)


def test_the_backend_cannot_lower_a_tail_call_yet() raises:
    var texts: List[String] = [
        tail_to("tail_call @sum %n, %z"),
        tail_to(
            "%p: ptr = funcaddr @sum @0\n  tail_call_indirect params(i64,"
            " i64) %p, %n, %z"
        ),
    ]
    var names: List[String] = ["tail_call", "tail_call_indirect"]
    for i in range(len(texts)):
        var m = parse_ok(texts[i])
        try:
            _ = compile(m)
        except ds:
            assert_equal(len(ds), 1, shown(ds))
            assert_equal(
                ds[0].message,
                String(
                    "the x86-64 backend cannot lower the op ",
                    names[i],
                    " yet",
                ),
            )
            assert_true(ds[0].func == Optional[String]("f"), shown(ds))
            continue
        raise Error(String("compile lowered a tail call:\n", texts[i]))


def module_of(parts: String) -> String:
    """A module of `parts` with the location table that it names."""
    return String(parts, "\nlocs {\n  @0 = unknown\n}\n")


def sum_and(funcs: String) -> String:
    """`@sum`, which a tail call may reach, and then `funcs`."""
    return module_of(
        String(
            (
                "func @sum(%n: i64, %acc: i64) -> i64 {\n^entry:\n  ret %acc"
                " @0\n}\n\n"
            ),
            funcs,
        )
    )


def test_a_pointer_that_stays_in_the_function_may_be_allocated() raises:
    valid(
        sum_and(
            String(
                "func @keep(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 @0\n",
                "  %z: i64 = const 0 @0\n",
                "  store nonatomic %z, %p @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        )
    )


def test_a_pointer_derived_from_an_allocation_may_not_be_passed() raises:
    _ = rejects(
        sum_and(
            String(
                "func @sink(%p: ptr) {\n^entry:\n  ret @0\n}\n\n",
                "func @leak(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 @0\n",
                "  call @sink %p @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        ),
        "a function with a tail call passes a pointer derived from its own",
    )


def test_a_pointer_derived_from_an_allocation_may_not_be_stored() raises:
    _ = rejects(
        sum_and(
            String(
                "func @leak(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 @0\n",
                "  %slot: ptr = alloca stack ptr @0\n",
                "  store nonatomic %p, %slot @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        ),
        "a function with a tail call passes a pointer derived from its own",
    )


def test_a_pointer_derived_from_an_allocation_may_not_be_exposed() raises:
    _ = rejects(
        sum_and(
            String(
                "func @leak(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 @0\n",
                "  %x: i64 = ptr_expose %p @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        ),
        "a function with a tail call passes a pointer derived from its own",
    )


def test_a_tail_call_passes_no_more_stack_bytes_than_its_caller_has() raises:
    var wide = String(
        "func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64,",
        " %g: i64, %h: i64) -> i64 {\n^entry:\n  ret %a @0\n}\n\n",
    )
    var args = "%z, %z, %z, %z, %z, %z, %z, %z"
    _ = rejects(
        sum_and(
            String(
                wide,
                "func @f() -> i64 {\n^entry:\n",
                "  %z: i64 = const 0 @0\n",
                "  tail_call @g ",
                args,
                " @0\n}\n",
            )
        ),
        "stack bytes, more than the 0 bytes of @f's incoming stack arguments",
    )
    valid(
        sum_and(
            String(
                wide,
                "func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64,",
                " %f: i64, %g: i64, %h: i64) -> i64 {\n^entry:\n",
                "  tail_call @g %a, %b, %c, %d, %e, %f, %g, %h @0\n}\n",
            )
        )
    )


def test_an_indirect_tail_call_checks_its_stated_stack_bytes() raises:
    var flat = String(
        "func @sink(%p: ptr) {\n^entry:\n  ret @0\n}\n\n",
    )
    _ = rejects(
        sum_and(
            String(
                flat,
                "func @f(%p: ptr) -> i64 {\n^entry:\n",
                "  %z: i64 = const 0 @0\n",
                "  tail_call_indirect params(i64, i64, i64, i64, i64, i64,",
                " i64, i64) %p, %z, %z, %z, %z, %z, %z, %z, %z @0\n}\n",
            )
        ),
        "tail_call_indirect passes arguments",
    )


def test_a_tail_calls_result_markers_agree_with_its_callees() raises:
    var unmarked = String(
        "func @g(%a: i32) -> i8 {\n^entry:\n",
        "  %b: i8 = trunc %a @0\n  ret %b @0\n}\n\n",
    )
    _ = rejects(
        sum_and(
            String(
                unmarked,
                "func @f(%a: i32) -> i8 sext {\n^entry:\n",
                "  tail_call @g %a @0\n}\n",
            )
        ),
        "does not mark its results as @f marks its own",
    )
    valid(
        sum_and(
            String(
                "func @g(%a: i32) -> i8 sext {\n^entry:\n",
                "  %b: i8 = trunc %a @0\n  ret %b @0\n}\n\n",
                "func @f(%a: i32) -> i8 sext {\n^entry:\n",
                "  tail_call @g %a @0\n}\n",
            )
        )
    )


def test_a_pointer_derived_by_ptradd_may_not_escape() raises:
    _ = rejects(
        sum_and(
            String(
                "func @sink(%p: ptr) {\n^entry:\n  ret @0\n}\n\n",
                "func @leak(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 @0\n",
                "  %k: i64 = const 1 @0\n",
                "  %q: ptr = ptradd %p, %k @0\n",
                "  call @sink %q @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        ),
        "a function with a tail call passes a pointer derived from its own",
    )
    _ = rejects(
        sum_and(
            String(
                "func @leak(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 @0\n",
                "  %k: i64 = const 1 @0\n",
                "  %q: ptr = ptradd %p, %k @0\n",
                "  %slot: ptr = alloca stack ptr @0\n",
                "  store nonatomic %q, %slot @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        ),
        "a function with a tail call passes a pointer derived from its own",
    )
    valid(
        sum_and(
            String(
                "func @keep(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 2 @0\n",
                "  %k: i64 = const 1 @0\n",
                "  %q: ptr = ptradd %p, %k @0\n",
                "  store nonatomic %n, %q @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        )
    )


def test_a_pointer_derived_by_fieldaddr_may_not_escape() raises:
    var pair = String(
        (
            "aggregate @pair() memory(0) size(16) align(8) field(0, i64)"
            " field(8, i64) {\n}\n\n"
        ),
    )
    _ = rejects(
        sum_and(
            String(
                pair,
                "func @sink(%p: ptr) {\n^entry:\n  ret @0\n}\n\n",
                "func @leak(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 2 @0\n",
                "  %f: ptr = fieldaddr @pair 1 %p @0\n",
                "  call @sink %f @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        ),
        "a function with a tail call passes a pointer derived from its own",
    )
    valid(
        sum_and(
            String(
                pair,
                "func @keep(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 2 @0\n",
                "  %f: ptr = fieldaddr @pair 1 %p @0\n",
                "  store nonatomic %n, %f @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        )
    )


def test_an_allocation_carried_by_a_block_argument_may_not_escape() raises:
    _ = rejects(
        sum_and(
            String(
                "func @sink(%p: ptr) {\n^entry:\n  ret @0\n}\n\n",
                "func @leak(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 @0\n",
                "  br ^next(%p) @0\n",
                "^next(%q: ptr):\n",
                "  call @sink %q @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        ),
        "a function with a tail call passes a pointer derived from its own",
    )
    valid(
        sum_and(
            String(
                "func @keep(%n: i64) -> i64 {\n^entry:\n",
                "  %p: ptr = alloca stack i64 @0\n",
                "  br ^next(%p) @0\n",
                "^next(%q: ptr):\n",
                "  store nonatomic %n, %q @0\n",
                "  tail_call @sum %n, %n @0\n}\n",
            )
        )
    )


def test_an_i128_argument_uses_two_eightbytes_on_the_stack() raises:
    var g = String(
        "func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64,",
        " %w: i128) -> i64 {\n^entry:\n  ret %a @0\n}\n\n",
    )
    _ = rejects(
        sum_and(
            String(
                g,
                "func @f() -> i64 {\n^entry:\n",
                "  %z: i64 = const 0 @0\n",
                "  %w: i128 = const 0 @0\n",
                "  tail_call @g %z, %z, %z, %z, %z, %z, %w @0\n}\n",
            )
        ),
        "passes arguments of 16 stack bytes, more than the 0 bytes",
    )
    valid(
        sum_and(
            String(
                g,
                "func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64,",
                " %f: i64, %w: i128) -> i64 {\n^entry:\n",
                "  tail_call @g %a, %b, %c, %d, %e, %f, %w @0\n}\n",
            )
        )
    )


def test_an_integer_over_128_bits_passes_in_memory() raises:
    var g = String(
        "func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %w: i192)",
        " -> i64 {\n^entry:\n  ret %a @0\n}\n\n",
    )
    _ = rejects(
        sum_and(
            String(
                g,
                "func @f() -> i64 {\n^entry:\n",
                "  %z: i64 = const 0 @0\n",
                "  %w: i192 = const 0 @0\n",
                "  tail_call @g %z, %z, %z, %z, %z, %w @0\n}\n",
            )
        ),
        "passes arguments of 32 stack bytes, more than the 0 bytes",
    )
    valid(
        sum_and(
            String(
                g,
                "func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64,",
                " %w: i192) -> i64 {\n^entry:\n",
                "  tail_call @g %a, %b, %c, %d, %e, %w @0\n}\n",
            )
        )
    )


def test_a_65_to_128_bit_float_takes_an_xmm_or_16_stack_bytes() raises:
    var g = String(
        "func @g(%a: f32, %b: f32, %c: f32, %d: f32, %e: f32, %f: f32,",
        " %g: f32, %h: f32, %w: f128) -> f32 {\n^entry:\n  ret %a @0\n}\n\n",
    )
    _ = rejects(
        sum_and(
            String(
                g,
                "func @f() -> f32 {\n^entry:\n",
                "  %x: f32 = const 0.0 @0\n",
                "  %w: f128 = const 0.0 @0\n",
                "  tail_call @g %x, %x, %x, %x, %x, %x, %x, %x, %w @0\n}\n",
            )
        ),
        "passes arguments of 16 stack bytes, more than the 0 bytes",
    )
    valid(
        sum_and(
            String(
                g,
                "func @f(%a: f32, %b: f32, %c: f32, %d: f32, %e: f32,",
                " %f: f32, %g: f32, %h: f32, %w: f128) -> f32 {\n^entry:\n",
                "  tail_call @g %a, %b, %c, %d, %e, %f, %g, %h, %w @0\n}\n",
            )
        )
    )


def test_a_hidden_result_pointer_counts_in_an_incoming_area() raises:
    var g = String(
        "func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64)",
        " -> i128, i128 {\n^entry:\n  %z: i128 = const 0 @0\n",
        "  ret %z, %z @0\n}\n\n",
    )
    _ = rejects(
        sum_and(
            String(
                g,
                "func @f() -> i128, i128 {\n^entry:\n",
                "  %z: i64 = const 0 @0\n",
                "  tail_call @g %z, %z, %z, %z, %z, %z @0\n}\n",
            )
        ),
        "passes arguments of 16 stack bytes, more than the 0 bytes",
    )
    valid(
        sum_and(
            String(
                g,
                "func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64,",
                " %f: i64) -> i128, i128 {\n^entry:\n",
                "  tail_call @g %a, %b, %c, %d, %e, %f @0\n}\n",
            )
        )
    )


def test_a_zext_marker_agrees_with_the_callees() raises:
    var marked = String(
        "func @g(%a: i32) -> i8 zext {\n^entry:\n",
        "  %b: i8 = trunc %a @0\n  ret %b @0\n}\n\n",
    )
    _ = rejects(
        sum_and(
            String(
                "func @g(%a: i32) -> i8 {\n^entry:\n",
                "  %b: i8 = trunc %a @0\n  ret %b @0\n}\n\n",
                "func @f(%a: i32) -> i8 zext {\n^entry:\n",
                "  tail_call @g %a @0\n}\n",
            )
        ),
        "does not mark its results as @f marks its own",
    )
    valid(
        sum_and(
            String(
                marked,
                "func @f(%a: i32) -> i8 zext {\n^entry:\n",
                "  tail_call @g %a @0\n}\n",
            )
        )
    )
    valid(
        sum_and(
            String(
                marked,
                "func @f(%a: i32) -> i8 {\n^entry:\n",
                "  tail_call @g %a @0\n}\n",
            )
        )
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
