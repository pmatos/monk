"""Calls with more than six arguments, of mixed widths, and the spec's
example module, run natively (pmatos/funk#20): the port of funk's
`crates/funk/tests/call_args.rs`.

The arguments past the sixth go on the stack (ADR-2026-10-30-1232), and no
argument is extended
(`docs/decisions/x86-64-backend-abi.md#calls-between-monk-functions`):
each caller here passes the sum of a parameter and 1, whose slot holds bits
above the value's width where the sum wraps, such as 128 for `127 + 1` at
`i8`, and each callee reads only the low bits of the one argument it
returns.
"""

from std.testing import TestSuite

from monk_x86_64.width import one_register

from monk_common import boundaries, build, expect, module, spell, wrap


def width(i: Int) -> UInt32:
    """The width of argument `i` of a call: the widths in turn."""
    var widths = one_register()
    return widths[i % len(widths)]


def pair_text(k: Int, j: Int) -> String:
    """`@via_K_J`, which takes `k` parameters of the widths in turn, adds 1
    to each, and passes the sums in reverse order to `@pick_K_J`, which
    returns its argument `j` extended by sign to `i64`."""
    var params = List[String]()
    for i in range(k):
        params.append(String("%p", i, ": i", width(i)))
    var via = String(
        "func @via_",
        k,
        "_",
        j,
        "(",
        String(", ").join(params),
        ") -> i64 {\n^entry:\n",
    )
    for i in range(k):
        var w = width(i)
        via += String("  %c", i, ": i", w, " = const ", spell(w, 1), " @0\n")
        via += String("  %d", i, ": i", w, " = add %p", i, ", %c", i, " @0\n")
    var args = List[String]()
    for i in reversed(range(k)):
        args.append(String("%d", i))
    via += String(
        "  %r: i64 = call @pick_",
        k,
        "_",
        j,
        " ",
        String(", ").join(args),
        " @0\n  ret %r @0\n}\n",
    )
    var qs = List[String]()
    for i in range(k):
        qs.append(String("%q", i, ": i", width(k - 1 - i)))
    var pick = String(
        "func @pick_",
        k,
        "_",
        j,
        "(",
        String(", ").join(qs),
        ") -> i64 {\n^entry:\n",
    )
    if width(k - 1 - j) == 64:
        pick += String("  ret %q", j, " @0\n}\n")
    else:
        pick += String("  %s: i64 = sext %q", j, " @0\n  ret %s @0\n}\n")
    return String(via, "\n", pick)


def test_calls_pass_more_than_six_arguments_of_mixed_widths() raises:
    var funcs = List[String]()
    for k in range(7, 13):
        for j in range(k):
            funcs.append(pair_text(k, j))
    var exe = build("call-args", module(funcs))
    for k in range(7, 13):
        for j in range(k):
            for shift in range(3):
                var vals = List[Int128]()
                for i in range(k):
                    var b = boundaries(width(i))
                    vals.append(b[(i + shift) % len(b)])
                var args: List[String] = [String("@via_", k, "_", j)]
                for i in range(k):
                    args.append(spell(width(i), vals[i]))
                # `@pick`'s argument `j` is `@via`'s sum `k - 1 - j`.
                var start = k - 1 - j
                var want = wrap(width(start), vals[start] + 1)
                expect(exe, args, [String(want)])


def test_the_spec_s_example_module_runs_and_sum10_gives_45() raises:
    # The text of `lean/Koan/Text/Example.lean`: `@sum10` calls `@sum`.
    var text = """func @sum(%n: i32) -> i32 {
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
    var exe = build("call-spec-sum", text)
    expect(exe, ["@sum10"], ["45"])
    var ns: List[String] = ["10", "0", "1", "100"]
    var wants: List[String] = ["45", "0", "0", "4950"]
    for i in range(len(ns)):
        expect(exe, ["@sum", ns[i]], [wants[i]])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
