"""The rules of `tail_call` and `tail_call_indirect` (#54,
ADR-2026-11-09-1553), as `lean/KoanTest/TailCalls.lean` checks them in the
spec.

A direct tail call names a function of the module, never a declaration,
passes its parameter types and returns the caller's result types. Each
module that validation rejects has an accepted neighbour. The indirect
form's attribute spells the types of its operands after a pointer of
memory zero, or its text does not decode. Both end their block and print
as they parse. The x86-64 backend lowers both forms, which test_x86_64_tail_call.mojo checks in detail."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.text.printer import print_module
from common import diagnostics, parse_err, parse_ok, rejects
from diag_checks import assert_no_diagnostics
from x86_64_common import compiled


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


def test_the_backend_lowers_a_tail_call() raises:
    var texts: List[String] = [
        tail_to("tail_call @sum %n, %z"),
        tail_to(
            "%p: ptr = funcaddr @sum @0\n  tail_call_indirect params(i64,"
            " i64) %p, %n, %z"
        ),
    ]
    for t in texts:
        var p = compiled(parse_ok(t))
        assert_true("\tleave\n" in p.module, t)
        assert_true("\tjmp\t" in p.module, t)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
