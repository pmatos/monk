"""Several results natively (pmatos/funk#31, ADR-2026-10-30-1232): mixed widths in one
list of results, calls with six or more arguments whose results go in
memory, so that the result area's address pushes an argument onto the
stack, and direct and mutual recursion that returns several values at every
width the backend lowers. Recursion stays at most 20 deep. The port of
funk's `crates/funk/tests/results_more.rs`.
"""

from std.testing import TestSuite

from monk_x86_64.width import one_register

from monk_common import boundaries, build, expect, module, spell, wrap
from monk_common_a import fill

comptime MIXED = """func @mixed(%a: i1, %b: i8, %c: i16, %d: i32, %e: i64) -> i64, i1, i16, i8, i32, i1, i64 {
^entry:
  %t: i1 = const true @0
  %na: i1 = add %a, %t @0
  %one: i8 = const 1 @0
  %b1: i8 = add %b, %one @0
  %m: i16 = const -1 @0
  %c1: i16 = add %c, %m @0
  ret %e, %na, %c1, %b1, %d, %a, %e @0
}

func @flip(%x: i16, %y: i1) -> i1, i16 {
^entry:
  ret %y, %x @0
}

func @mixed_use(%a: i1, %b: i8, %c: i16, %d: i32, %e: i64) -> i8, i1, i16, i64, i1 {
^entry:
  %r0: i64, %r1: i1, %r2: i16, %r3: i8, %r4: i32, %r5: i1, %r6: i64 = call @mixed %a, %b, %c, %d, %e @0
  %f0: i1, %f1: i16 = call @flip %r2, %r1 @0
  %zero: i8 = const 0 @0
  %neg: i1 = icmp slt %r3, %zero @0
  %w: i64 = sext %r4 @0
  %sum: i64 = add %w, %r6 @0
  ret %r3, %neg, %f1, %sum, %f0 @0
}
"""
"""`@mixed` returns seven results of five widths, in memory: `e`, `!a`
(`a + true`, whose slot holds 2 for `true`), `c - 1`, `b + 1`, `d`, `a`
and `e`. `@flip` returns two of other widths in registers. `@mixed_use`
passes two results of `@mixed` on to `@flip`, compares one, extends
another and adds it to a third."""


def mixed_widths() -> List[UInt32]:
    """The widths of `@mixed`'s parameters."""
    return [1, 8, 16, 32, 64]


def rotated(widths: List[UInt32], r: Int) -> List[Int128]:
    """The values of `iW` for each width of `widths`: the boundary values,
    rotated by `r`."""
    var res = List[Int128]()
    for k in range(len(widths)):
        var b = boundaries(widths[k])
        res.append(b[(k + r) % len(b)])
    return res^


def line(
    name: String, widths: List[UInt32], vals: List[Int128]
) -> List[String]:
    var res: List[String] = [name]
    for i in range(min(len(widths), len(vals))):
        res.append(spell(widths[i], wrap(widths[i], vals[i])))
    return res^


def tail(var xs: List[String]) -> List[String]:
    """`xs` without its first item."""
    _ = xs.pop(0)
    return xs^


def test_results_of_mixed_widths_come_back_in_order() raises:
    var exe = build("results-mixed", module([MIXED]))
    for r in range(5):
        var p = rotated(mixed_widths(), r)
        var a = p[0]
        var b = p[1]
        var c = p[2]
        var d = p[3]
        var e = p[4]
        var args = line("@mixed", mixed_widths(), p)
        var want = line(
            "",
            [64, 1, 16, 8, 32, 1, 64],
            [e, a + 1, c - 1, b + 1, d, a, e],
        )
        expect(exe, args, tail(want^))
        var b1 = wrap(8, b + 1)
        var neg = Int128(-1) if b1 < 0 else Int128(0)
        want = line("", [8, 1, 16, 64, 1], [b1, neg, c - 1, d + e, a + 1])
        args = line("@mixed_use", mixed_widths(), p)
        expect(exe, args, tail(want^))


def params_of(widths: List[UInt32]) -> String:
    var p = List[String]()
    for k in range(len(widths)):
        p.append(String("%p", k, ": i", widths[k]))
    return String(", ").join(p)


def args_of(n: Int) -> String:
    var p = List[String]()
    for k in range(n):
        p.append(String("%p", k))
    return String(", ").join(p)


def many_text() -> String:
    """`@spread` takes eight arguments of the widths of `spread` and returns
    five results, in memory, so the area's address goes in `%rdi` and three
    arguments go on the stack. `@six` takes six, the sixth of them then on
    the stack, and `@six_call` passes results of one call to the next."""
    return fill(
        """func @spread({spread}) -> i16, i8, i1, i64, i32 {
^entry:
  %c8: i8 = const 1 @0
  %c16: i16 = const 1 @0
  %c64: i64 = const 1 @0
  %q7: i16 = add %p7, %c16 @0
  %q6: i8 = add %p6, %c8 @0
  %q4: i64 = add %p4, %c64 @0
  ret %q7, %q6, %p5, %q4, %p3 @0
}

func @spread_call({spread}) -> i32, i64, i1, i8, i16 {
^entry:
  %r0: i16, %r1: i8, %r2: i1, %r3: i64, %r4: i32 = call @spread {args8} @0
  ret %r4, %r3, %r2, %r1, %r0 @0
}

func @six({six}) -> i64, i8, i1 {
^entry:
  ret %p5, %p0, %p4 @0
}

func @six_call({six}) -> i1, i64, i8, i64 {
^entry:
  %a: i64, %b: i8, %c: i1 = call @six {args6} @0
  %d: i64, %e: i8, %f: i1 = call @six %b, %p1, %p2, %a, %c, %p3 @0
  ret %f, %d, %e, %a @0
}
""",
        ["spread", "six", "args8", "args6"],
        [params_of(spread()), params_of(six()), args_of(8), args_of(6)],
    )


def spread() -> List[UInt32]:
    return [1, 8, 16, 32, 64, 1, 8, 16]


def six() -> List[UInt32]:
    return [8, 16, 32, 64, 1, 64]


def test_calls_of_six_and_more_arguments_return_results_in_memory() raises:
    var exe = build("results-many", module([many_text()]))
    for r in range(5):
        var p = rotated(spread(), r)
        var want = line(
            "",
            [16, 8, 1, 64, 32],
            [p[7] + 1, p[6] + 1, p[5], p[4] + 1, p[3]],
        )
        expect(exe, line("@spread", spread(), p), tail(want^))
        want = line(
            "",
            [32, 64, 1, 8, 16],
            [p[3], p[4] + 1, p[5], p[6] + 1, p[7] + 1],
        )
        expect(exe, line("@spread_call", spread(), p), tail(want^))
        var q = rotated(six(), r)
        want = line("", [64, 8, 1], [q[5], q[0], q[4]])
        expect(exe, line("@six", six(), q), tail(want^))
        want = line("", [1, 64, 8, 64], [q[4], q[3], q[0], q[5]])
        expect(exe, line("@six_call", six(), q), tail(want^))


def half(w: UInt32, name: String, other: String, at_zero: String) -> String:
    return fill(
        """func @{name}_{w}(%n: {t}) -> i1, {t}, {t} {
^entry:
  %zero: {t} = const {zero} @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^stop, ^more @0
^stop:
  %r: i1 = const {at_zero} @0
  ret %r, %zero, %zero @0
^more:
  %one: {t} = const {one} @0
  %m: {t} = sub %n, %one @0
  %p: i1, %k: {t}, %d: {t} = call @{other}_{w} %m @0
  %k1: {t} = add %k, %one @0
  %two: {t} = const {two} @0
  %d2: {t} = add %d, %two @0
  ret %p, %k1, %d2 @0
}
""",
        ["name", "other", "at_zero", "w", "t", "zero", "one", "two"],
        [
            name,
            other,
            at_zero,
            String(w),
            String("i", w),
            spell(w, 0),
            spell(w, 1),
            spell(w, 2),
        ],
    )


def recursion_text(w: UInt32) -> String:
    """`@fibs_W` returns two consecutive Fibonacci numbers, in registers;
    `@trib_W` three consecutive Tribonacci numbers, in memory; `@even_W`
    and `@odd_W` call each other and return whether `n` is even or odd,
    `n` and `2n`."""
    return (
        fill(
            """func @fibs_{w}(%n: {t}) -> {t}, {t} {
^entry:
  %zero: {t} = const {zero} @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^base, ^rec @0
^base:
  %one: {t} = const {one} @0
  ret %zero, %one @0
^rec:
  %one1: {t} = const {one} @0
  %m: {t} = sub %n, %one1 @0
  %a: {t}, %b: {t} = call @fibs_{w} %m @0
  %s: {t} = add %a, %b @0
  ret %b, %s @0
}

func @trib_{w}(%n: {t}) -> {t}, {t}, {t} {
^entry:
  %zero: {t} = const {zero} @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^base, ^rec @0
^base:
  %one: {t} = const {one} @0
  ret %zero, %zero, %one @0
^rec:
  %one1: {t} = const {one} @0
  %m: {t} = sub %n, %one1 @0
  %a: {t}, %b: {t}, %c: {t} = call @trib_{w} %m @0
  %ab: {t} = add %a, %b @0
  %s: {t} = add %ab, %c @0
  ret %b, %c, %s @0
}

""",
            ["w", "t", "zero", "one"],
            [String(w), String("i", w), spell(w, 0), spell(w, 1)],
        )
        + String(
            half(w, "even", "odd", "true"),
            "\n",
            half(w, "odd", "even", "false"),
        )
    )


def counts(w: UInt32) -> List[Int128]:
    """The counts to recurse on at `iW`, at most 20, spelled as `iW`
    values."""
    if w == 1:
        return [0, 1]
    return [0, 1, 2, 3, 5, 7, 10, 12, 13, 15, 16, 17, 20]


def sequence(n: Int128, start: List[Int128]) -> List[Int128]:
    var v = start.copy()
    while Int128(len(v)) < n + Int128(len(start)):
        var k = len(v)
        var s = Int128(0)
        for i in range(k - len(start), k):
            s += v[i]
        v.append(s)
    return v^


def test_direct_and_mutual_recursion_return_several_values_at_every_width() raises:
    for w in one_register():
        var exe = build(String("results-rec-", w), module([recursion_text(w)]))
        for n in counts(w):
            var arg = spell(w, wrap(w, n))
            var fib = sequence(n, [0, 1])
            var f = Int(n)
            expect(
                exe,
                [String("@fibs_", w), arg],
                [spell(w, wrap(w, fib[f])), spell(w, wrap(w, fib[f + 1]))],
            )
            var trib = sequence(n, [0, 0, 1])
            var t = List[String]()
            for i in range(Int(n), len(trib)):
                t.append(spell(w, wrap(w, trib[i])))
            expect(exe, [String("@trib_", w), arg], t)
            var even = spell(1, Int128(-1) if n % 2 == 0 else Int128(0))
            var odd = spell(1, Int128(-1) if n % 2 == 1 else Int128(0))
            var sn = spell(w, wrap(w, n))
            var s2n = spell(w, wrap(w, 2 * n))
            expect(exe, [String("@even_", w), arg], [even, sn, s2n])
            expect(exe, [String("@odd_", w), arg], [odd, sn, s2n])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
