"""Loops built from `br` and `cond_br` (pmatos/funk#19), run natively at every width
the backend lowers: the spec's `@sum` (`lean/Koan/Text/Example.lean`), an
iterative factorial and Euclid's gcd. Each loop passes its state round as
block arguments, so each trip is a parallel move
(`docs/decisions/x86-64-backend-lowering.md#block-arguments`), and each
test of a loop is a `cond_br` on an `icmp`
(`docs/decisions/x86-64-backend.md#values-and-widths`). The port of funk's
`crates/funk/tests/loops.rs`.

A loop runs once per unit of its input, so the inputs here are the
boundary values of each width that end within 2^15 trips, and small values
whose results wrap.
"""

from std.testing import TestSuite, assert_equal

from monk_x86_64.width import one_register

from monk_common import (
    boundaries,
    build,
    expect,
    expect_any,
    module,
    spell,
    wrap,
)
from monk_common_a import fill, opt

comptime TRIPS = Int128(1) << 15
"""The most trips a test asks a loop to make."""


def sum_text(w: UInt32) -> String:
    """The spec's `@sum` at `iW`: the integers from 0 up to `%n`, with
    `nsw`."""
    return fill(
        """func @sum_{w}(%n: i{w}) -> i{w} {
^entry:
  %zero: i{w} = const {zero} @0
  br ^loop(%zero, %zero) @0
^loop(%i: i{w}, %acc: i{w}):
  %done: i1 = icmp sge %i, %n @0
  cond_br %done, ^exit(%acc), ^body @0
^body:
  %acc1: i{w} = add nsw %acc, %i @0
  %one: i{w} = const {one} @0
  %i1: i{w} = add nsw %i, %one @0
  br ^loop(%i1, %acc1) @0
^exit(%r: i{w}):
  ret %r @0
}
""",
        ["w", "zero", "one"],
        [String(w), spell(w, 0), spell(w, 1)],
    )


def sum(w: UInt32, n: Int128) -> Optional[Int128]:
    """`@sum` at `iW` on `n`: nothing where an `add nsw` overflows, which
    gives poison. `%i` counts up to `n`, which is at most the maximum, so
    only `%acc` can overflow."""
    var total = Int128(0)
    var i = Int128(0)
    while i < n:
        total += i
        i += 1
    if wrap(w, total) == total:
        return total
    return None


def fact_text(w: UInt32) -> String:
    """An iterative factorial at `iW`, with no flags: `%acc` takes the
    product of `%i` while `%i` is above zero, read as signed."""
    return fill(
        """func @fact_{w}(%n: i{w}) -> i{w} {
^entry:
  %one: i{w} = const {one} @0
  %zero: i{w} = const {zero} @0
  br ^loop(%n, %one) @0
^loop(%i: i{w}, %acc: i{w}):
  %more: i1 = icmp sgt %i, %zero @0
  cond_br %more, ^body, ^exit(%acc) @0
^body:
  %acc1: i{w} = mul %acc, %i @0
  %i1: i{w} = sub %i, %one @0
  br ^loop(%i1, %acc1) @0
^exit(%r: i{w}):
  ret %r @0
}
""",
        ["w", "zero", "one"],
        [String(w), spell(w, 0), spell(w, 1)],
    )


def fact(w: UInt32, n: Int128) -> Int128:
    """The factorial of `n` at `iW`, wrapped: 1 when `n` is not above
    zero."""
    var acc = Int128(1)
    var i = Int128(1)
    while i <= n:
        acc = wrap(w, acc * i)
        i += 1
    return wrap(w, acc)


def gcd_text(w: UInt32) -> String:
    """Euclid's gcd at `iW`, on the values read as unsigned. Each trip
    passes `%x mod %y` and `%y` to `^loop(%y, %x)`: the move into `%x`
    must read `%y` before the move into `%y`, which the branch writes
    first, writes it."""
    return fill(
        """func @gcd_{w}(%a: i{w}, %b: i{w}) -> i{w} {
^entry:
  %zero: i{w} = const {zero} @0
  br ^loop(%b, %a) @0
^loop(%y: i{w}, %x: i{w}):
  %done: i1 = icmp eq %y, %zero @0
  cond_br %done, ^exit(%x), ^body @0
^body:
  %r: i{w} = urem %x, %y @0
  br ^loop(%r, %y) @0
^exit(%g: i{w}):
  ret %g @0
}
""",
        ["w", "zero"],
        [String(w), spell(w, 0)],
    )


def gcd(w: UInt32, a: Int128, b: Int128) -> Int128:
    """The gcd of `a` and `b` read as unsigned at `iW`, read back as
    signed."""
    var m = Int128(1) << Int128(w)
    var x = a % m
    var y = b % m
    while y != 0:
        var r = x % y
        x = y
        y = r
    return wrap(w, x)


def test_the_models_give_what_lean_gives() raises:
    # `lean/KoanTest/Loops.lean` (#81): `@sum` gives 45 at 10, and its loop
    # at i8 overflows `add nsw` past 15; 5! is 120; gcd(1071, 462) is 21.
    assert_equal(opt(sum(32, 10)), "Some(45)")
    assert_equal(opt(sum(8, 16)), "Some(120)")
    assert_equal(opt(sum(8, 17)), "None")
    assert_equal(opt(sum(1, -1)), "Some(0)")
    assert_equal(fact(64, 5), 120)
    assert_equal(fact(64, 20), 2_432_902_008_176_640_000)
    assert_equal(fact(8, 5), 120)
    assert_equal(fact(8, 6), wrap(8, 720))
    assert_equal(fact(1, -1), -1)
    assert_equal(gcd(64, 1071, 462), 21)
    assert_equal(gcd(8, -1, 5), 5)
    assert_equal(gcd(8, -128, 96), 32)
    assert_equal(gcd(16, 0, 0), 0)


def inputs(w: UInt32) -> List[Int128]:
    """Inputs of `iW` for a loop that runs once per unit: the boundary
    values that end within `TRIPS` trips, and small ones whose results
    wrap."""
    var res = List[Int128]()
    for n in boundaries(w):
        if n <= TRIPS:
            res.append(n)
    var small: List[Int128] = [
        2,
        3,
        5,
        10,
        12,
        13,
        15,
        16,
        17,
        20,
        21,
        25,
        100,
        255,
        256,
    ]
    for n in small:
        var v = wrap(w, n)
        if v not in res:
            res.append(v)
    return res^


def run(
    exe: String,
    w: UInt32,
    name: String,
    args: List[Int128],
    want: Optional[Int128],
) raises:
    var all: List[String] = [String("@", name, "_", w)]
    for v in args:
        all.append(spell(w, v))
    if case .Some(v) = want:
        expect(exe, all, [spell(w, v)])
    else:
        expect_any(exe, all, w)


def test_the_spec_s_sum_runs_and_gives_45_at_10() raises:
    # The text of `lean/Koan/Text/Example.lean`, without `@sum10`, which
    # calls it and runs in `test_monk_call_args.mojo`.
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

locs {
  @0 = unknown
  @1 = "sum.c":2:3 to 2:15
  @2 = "sum.c":3:10 to 3:16
  @3 = "sum.c":4:5 to 4:17
  @4 = "sum.c":6:3 to 6:14
}
"""
    var exe = build("loops-spec-sum", text)
    var ns: List[String] = ["10", "0", "1", "2", "-7"]
    var wants: List[String] = ["45", "0", "0", "1", "0"]
    for i in range(len(ns)):
        expect(exe, ["@sum", ns[i]], [wants[i]])
    expect(exe, ["@sum", "1000"], ["499500"])


def test_sum_factorial_and_gcd_run_at_every_width() raises:
    for w in one_register():
        var exe = build(
            String("loops-", w),
            module([sum_text(w), fact_text(w), gcd_text(w)]),
        )
        for n in inputs(w):
            run(exe, w, "sum", [n], sum(w, n))
            run(exe, w, "fact", [n], fact(w, n))
        var pairs = boundaries(w)
        var more: List[Int128] = [12, 18, 35, 64, 96, 462, 1071]
        for v in more:
            pairs.append(wrap(w, v))
        for a in pairs:
            for b in pairs:
                run(exe, w, "gcd", [a, b], gcd(w, a, b))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
