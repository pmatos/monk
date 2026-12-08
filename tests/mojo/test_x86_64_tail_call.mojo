"""How the x86-64 backend lowers the proper tail calls `tail_call` and
`tail_call_indirect` (#54, ADR-2026-11-09-1553): a frame teardown and a
jump, with the callee's arguments in the registers where System V passes
them and its stack arguments in the caller's incoming area above `%rbp`
(`docs/decisions/x86-64-backend-tail-calls.md`). The stack
figure counts a tail edge as replacing the frame rather than adding to it.
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.program import compile
from common import parse_ok
from x86_64_common import compiled, lowered_needs


def assembly(text: String) raises -> String:
    """The module's assembly of the core text `text`."""
    return compiled(parse_ok(text)).module


def reported(text: String) raises -> List[Diagnostic]:
    """The diagnostics that `compile` raises for the core text `text`, or
    fails the test when it lowers the module."""
    var m = parse_ok(text)
    try:
        _ = compile(m)
    except ds:
        return ds^
    raise Error(String("the backend lowered\n", text))


def assert_has(asm: String, lines: List[String]) raises:
    """Asserts that `asm` holds the instructions `lines`, each on a line of
    its own, in a row."""
    var want = String()
    for l in lines:
        want += String("\t", l, "\n")
    assert_true(want in asm, String(want, "\nnot in\n", asm))


def message(ds: List[Diagnostic]) -> String:
    """The message of each diagnostic on a line of its own."""
    var out = String()
    for d in ds:
        out += String(d.message, "\n")
    return out^


comptime SELF = """func @sum(%n: i64, %acc: i64) -> i64 {
^entry:
  %z: i64 = const 1 @0
  tail_call @sum %n, %z @0
}

locs {
  @0 = unknown
}
"""
"""`@sum` tail-calls itself with a constant, so `%z` has a slot of its
own after the parameters."""

comptime SEVEN = """func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g: i64) -> i64 {
^entry:
  ret %g @0
}

func @f(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g: i64) -> i64 {
^entry:
  tail_call @g %a, %b, %c, %d, %e, %f, %g @0
}

locs {
  @0 = unknown
}
"""
"""`@f` takes seven parameters, so its caller passes the seventh on the
stack: `@f` may pass the seventh of `@g` there in turn."""


def test_a_tail_call_drops_the_frame_and_jumps() raises:
    var asm = assembly(SELF)
    assert_has(
        asm,
        [
            "# tail_call @sum %n, %z @0",
            "movq\t-8(%rbp), %rdi",
            "movq\t-24(%rbp), %rsi",
            "leave",
            "jmp\tsum",
        ],
    )
    assert_false("\tcall\tsum\n" in asm, asm)


def test_a_stack_argument_goes_in_the_callers_incoming_area() raises:
    var asm = assembly(SEVEN)
    assert_has(
        asm,
        [
            "# tail_call @g %a, %b, %c, %d, %e, %f, %g @0",
            "movq\t-56(%rbp), %rax",
            "movq\t%rax, 16(%rbp)",
            "movq\t-8(%rbp), %rdi",
            "movq\t-16(%rbp), %rsi",
            "movq\t-24(%rbp), %rdx",
            "movq\t-32(%rbp), %rcx",
            "movq\t-40(%rbp), %r8",
            "movq\t-48(%rbp), %r9",
            "leave",
            "jmp\tg",
        ],
    )


def test_a_tail_call_forwards_the_result_areas_address() raises:
    var text = """func @g(%a: i64) -> i64, i64, i64 {
^entry:
  ret %a, %a, %a @0
}

func @f(%a: i64) -> i64, i64, i64 {
^entry:
  tail_call @g %a @0
}

locs {
  @0 = unknown
}
"""
    var asm = assembly(text)
    assert_has(
        asm,
        [
            "# tail_call @g %a @0",
            "movq\t-16(%rbp), %rdi",
            "movq\t-8(%rbp), %rsi",
            "leave",
            "jmp\tg",
        ],
    )


def test_a_picked_tail_call_loads_its_target_before_the_frame_goes() raises:
    var text = """func @sum(%n: i64, %acc: i64) -> i64 {
^entry:
  ret %acc @0
}

func @p(%n: i64) -> i64 {
^entry:
  %p: ptr = funcaddr @sum @0
  %z: i64 = const 0 @0
  tail_call_indirect params(i64, i64) %p, %n, %z @0
}

locs {
  @0 = unknown
}
"""
    var asm = assembly(text)
    assert_has(
        asm,
        [
            "# tail_call_indirect params(i64, i64) %p, %n, %z @0",
            "movq\t-8(%rbp), %rdi",
            "movq\t-24(%rbp), %rsi",
            "movq\t-16(%rbp), %r11",
            "leave",
            "jmp\t*%r11",
        ],
    )
    assert_false("\tcall\t*%r11\n" in asm, asm)


def test_a_tail_call_beyond_the_incoming_area_is_rejected() raises:
    var text = """func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g: i64) -> i64 {
^entry:
  ret %g @0
}

func @f() -> i64 {
^entry:
  %a: i64 = const 1 @0
  %b: i64 = const 2 @0
  %c: i64 = const 3 @0
  %d: i64 = const 4 @0
  %e: i64 = const 5 @0
  %f: i64 = const 6 @0
  %g: i64 = const 7 @0
  tail_call @g %a, %b, %c, %d, %e, %f, %g @0
}

locs {
  @0 = unknown
}
"""
    var ds = reported(text)
    assert_equal(len(ds), 1, message(ds))
    assert_true(
        "the tail call passes 16 bytes of stack arguments, and the caller's"
        " incoming area holds 0"
        in ds[0].message,
        message(ds),
    )


def test_a_picked_tail_call_beyond_the_incoming_area_is_rejected() raises:
    var text = """func @g(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g: i64) -> i64 {
^entry:
  ret %g @0
}

func @p() -> i64 {
^entry:
  %a: i64 = const 1 @0
  %b: i64 = const 2 @0
  %c: i64 = const 3 @0
  %d: i64 = const 4 @0
  %e: i64 = const 5 @0
  %f: i64 = const 6 @0
  %g: i64 = const 7 @0
  %p: ptr = funcaddr @g @0
  tail_call_indirect params(i64, i64, i64, i64, i64, i64, i64) %p, %a, %b, %c, %d, %e, %f, %g @0
}

locs {
  @0 = unknown
}
"""
    var ds = reported(text)
    assert_equal(len(ds), 1, message(ds))
    assert_true(
        "the tail call passes 16 bytes of stack arguments, and the caller's"
        " incoming area holds 0"
        in ds[0].message,
        message(ds),
    )


def test_the_stack_figure_keeps_one_frame_for_a_tail_chain() raises:
    var text = """func @sum(%n: i64, %acc: i64) -> i64 {
^entry:
  %z: i64 = const 1 @0
  tail_call @sum %n, %z @0
}

func @start(%n: i64) -> i64 {
^entry:
  %z: i64 = const 0 @0
  tail_call @sum %n, %z @0
}

locs {
  @0 = unknown
}
"""
    var got = lowered_needs(text)
    assert_equal(len(got), 2)
    assert_equal(got[0].bytes, 48)
    assert_false(got[0].unbounded)
    assert_equal(got[1].bytes, 48)
    assert_false(got[1].unbounded)


def test_a_tail_cycle_takes_the_deepest_member_frame() raises:
    var text = """func @f(%a: i64) -> i64 {
^entry:
  tail_call @g %a @0
}

func @g(%a: i64) -> i64 {
^entry:
  %x: i64 = const 1 @0
  %y: i64 = const 2 @0
  tail_call @f %a @0
}

locs {
  @0 = unknown
}
"""
    var got = lowered_needs(text)
    assert_equal(got[0].bytes, 48)
    assert_equal(got[1].bytes, 48)
    assert_false(got[0].unbounded)
    assert_false(got[1].unbounded)


def test_the_entry_table_keeps_a_tail_chain_bounded() raises:
    # `@sum` needs 48 bytes: its frame of 32, its return address and saved
    # `%rbp`. The wrapper adds 16 and its own frame of 16, and the runtime
    # 16 KiB, all rounded up to a page: 20480. The row marks it bounded.
    var tail = compiled(parse_ok(SELF))
    assert_true("__funk_entry_0, 20480, 0\n" in tail.entry, tail.entry)
    var call = compiled(
        parse_ok(
            """func @sum(%n: i64, %acc: i64) -> i64 {
^entry:
  %z: i64 = const 1 @0
  %r: i64 = call @sum %n, %z @0
  ret %r @0
}

locs {
  @0 = unknown
}
"""
        )
    )
    assert_true("__funk_entry_0, 20480, 1\n" in call.entry, call.entry)


def test_an_ordinary_recursion_stays_unbounded() raises:
    var text = """func @sum(%n: i64, %acc: i64) -> i64 {
^entry:
  %z: i64 = const 1 @0
  %r: i64 = call @sum %n, %z @0
  ret %r @0
}

func @start(%n: i64) -> i64 {
^entry:
  %z: i64 = const 0 @0
  %r: i64 = call @sum %n, %z @0
  ret %r @0
}

locs {
  @0 = unknown
}
"""
    var got = lowered_needs(text)
    assert_true(got[0].unbounded)
    assert_true(got[1].unbounded)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
