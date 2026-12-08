"""A native run of a proper tail call reuses the caller's frame (#54,
ADR-2026-11-09-1553): a tail-recursive function of 10,000,000 calls runs
on the default 8 MiB stack, which the same recursion through `call` and
`ret` outgrows. A tail call's stack arguments reach the callee in the
caller's incoming area, for the fixed and the picked forms.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_run import Ran
from x86_64_run import built, fresh_dir, run, run_limited
from common import parse_ok


comptime TAIL = """func @sum(%n: i64, %acc: i64) -> i64 {
^entry:
  %zero: i64 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^out, ^more @0
^out:
  ret %acc @0
^more:
  %one: i64 = const 1 @0
  %next: i64 = sub %n, %one @0
  %total: i64 = add %acc, %n @0
  tail_call @sum %next, %total @0
}

func @start(%n: i64) -> i64 {
^entry:
  %zero: i64 = const 0 @0
  tail_call @sum %n, %zero @0
}

func @pick(%n: i64) -> i64 {
^entry:
  %p: ptr = funcaddr @sum @0
  %zero: i64 = const 0 @0
  tail_call_indirect params(i64, i64) %p, %n, %zero @0
}

func @sum7(%n: i64, %a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %acc: i64) -> i64 {
^entry:
  %zero: i64 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^out, ^more @0
^out:
  ret %acc @0
^more:
  %one: i64 = const 1 @0
  %next: i64 = sub %n, %one @0
  %total: i64 = add %acc, %n @0
  tail_call @sum7 %next, %a, %b, %c, %d, %e, %total @0
}

func @forward7(%n: i64, %a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %acc: i64) -> i64 {
^entry:
  tail_call @sum7 %n, %a, %b, %c, %d, %e, %acc @0
}

func @pick7(%n: i64, %a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %acc: i64) -> i64 {
^entry:
  %p: ptr = funcaddr @sum7 @0
  tail_call_indirect params(i64, i64, i64, i64, i64, i64, i64) %p, %n, %a, %b, %c, %d, %e, %acc @0
}

func @sum3(%n: i64, %acc: i64) -> i64, i64, i64 {
^entry:
  %zero: i64 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^out, ^more @0
^out:
  ret %acc, %acc, %acc @0
^more:
  %one: i64 = const 1 @0
  %next: i64 = sub %n, %one @0
  %total: i64 = add %acc, %n @0
  tail_call @sum3 %next, %total @0
}

func @mem(%n: i64) -> i64, i64, i64 {
^entry:
  %zero: i64 = const 0 @0
  tail_call @sum3 %n, %zero @0
}

locs {
  @0 = unknown
}
"""
"""`@sum` sums `%n` down to zero into `%acc` by a proper tail call, and
`@start` and `@pick` enter it by the fixed and the picked form. `@sum7`
does the same with seven parameters, so the seventh arrives on the
stack, and `@forward7` and `@pick7` enter it in turn. `@sum3` returns
three results, which go in memory, so a tail call forwards the address of
the caller's result area; `@mem` enters it."""

comptime CALL = """func @sum(%n: i64, %acc: i64) -> i64 {
^entry:
  %zero: i64 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^out, ^more @0
^out:
  ret %acc @0
^more:
  %one: i64 = const 1 @0
  %next: i64 = sub %n, %one @0
  %total: i64 = add %acc, %n @0
  %r: i64 = call @sum %next, %total @0
  ret %r @0
}

locs {
  @0 = unknown
}
"""
"""The negative control: the same recursion with `call` and `ret`, which
keeps every waiting caller's frame."""

comptime TEN_MILLION = 10_000_000
"""The depth of the acceptance criterion of #54: a tail-recursive function
of 10,000,000 calls runs on the default 8 MiB stack."""


def eight_mib() -> List[String]:
    """The default stack limit of a process: 8 MiB."""
    var limits = List[String]()
    limits.append("-s 8192")
    return limits^


def report(ran: Ran) -> String:
    """A run's exit status and what it wrote, as one string to compare."""
    return String(ran.status, "|", ran.stdout, "|", ran.stderr)


def printed(ran: Ran, value: String) raises:
    """Checks that `ran` exited with 0, printed `value` and wrote nothing
    to standard error."""
    assert_equal(
        report(ran), report(Ran(0, String('{"values":["', value, '"]}\n'), ""))
    )


def executable(name: String, text: String) raises -> String:
    """Builds the core text `text` into a fresh executable named `name`."""
    var exe = String(fresh_dir(String("tail-call-", name)), "/", name)
    _ = built(parse_ok(text), exe)
    return exe^


def test_ten_million_tail_calls_run_on_an_eight_mebibyte_stack() raises:
    var exe = executable("tail", TAIL)
    printed(
        run_limited(eight_mib(), exe, ["@start", String(TEN_MILLION)]),
        "50000005000000",
    )


def test_a_picked_tail_call_runs_ten_million_deep_too() raises:
    var exe = executable("pick", TAIL)
    printed(
        run_limited(eight_mib(), exe, ["@pick", String(TEN_MILLION)]),
        "50000005000000",
    )


def test_a_tail_call_passes_its_stack_argument_to_the_callee() raises:
    var exe = executable("stack", TAIL)
    var argv: List[String] = [
        "@forward7",
        "100000",
        "0",
        "0",
        "0",
        "0",
        "0",
        "0",
    ]
    printed(run(exe, argv), "5000050000")
    argv[0] = "@pick7"
    printed(run(exe, argv), "5000050000")


def test_a_tail_call_forwards_the_result_areas_address() raises:
    var exe = executable("results", TAIL)
    printed(
        run(exe, ["@mem", "1000"]),
        String("500500", '","', "500500", '","', "500500"),
    )


def test_call_and_ret_run_out_of_stack_at_ten_million() raises:
    var exe = executable("call", CALL)
    var out = run_limited(eight_mib(), exe, ["@sum", String(TEN_MILLION), "0"])
    assert_equal(out.status, 2, out.stderr)
    assert_equal(out.stdout, "")
    assert_true(
        out.stderr.endswith(
            "ran out of the 8388608 bytes of stack reserved for it\n"
        ),
        out.stderr,
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
