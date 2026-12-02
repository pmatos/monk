"""The bitwise ops `and`, `or` and `xor`, and the shifts `shl`, `lshr` and
`ashr`, run natively at every width the backend lowers (pmatos/funk#15): the port of
funk's `crates/funk/tests/bitwise.rs`. The bitwise ops run on every pair
of boundary values. The shifts run each boundary value by the amounts 0, 1
and `N - 1`, which must give the exact result, and by `N`, `N + 1` and
the boundary values read as unsigned, of which those of `N` or more give
poison: any value of the type refines it (ADR-2026-10-29-2008), so there a
test asks only for a value of the type. At `i1` the amounts are `false`
(0) and `true` (1, which is `N`). A shift whose operands are sums that
wrap, so that the bits above `N` in their registers are not an extension
of their values, gives the exact result too
(`docs/decisions/x86-64-backend.md#values-and-widths`).
"""

from std.testing import TestSuite, assert_true

from monk_x86_64.width import one_register

from monk_common import (
    boundaries,
    build,
    expect,
    expect_any,
    func,
    module,
    spell,
    wrap,
)
from monk_common_b import opt


def exact(
    w: UInt32, op: String, a: Int128, b: Int128
) raises -> Optional[Int128]:
    """The result of `op` on `a` and `b`, two values of `iW` read as
    signed, or nothing where it is poison: a shift by an amount, read as
    unsigned, of `N` or more."""
    var m = Int128(1) << Int128(w)
    var amount = b % m
    var r: Int128
    if op == "and":
        r = a & b
    elif op == "or":
        r = a | b
    elif op == "xor":
        r = a ^ b
    elif amount >= Int128(w):
        return None
    elif op == "shl":
        r = a << amount
    elif op == "lshr":
        r = (a % m) >> amount
    elif op == "ashr":
        r = a >> amount
    else:
        raise Error("no op ", op)
    return wrap(w, r)


def in_range(w: UInt32) -> List[Int128]:
    """The shift amounts that are less than `N`: 0, 1 and `N - 1`, or at
    `i1` only 0."""
    var ks = List[Int128]()
    for k in [Int128(0), Int128(1), Int128(w) - 1]:
        if k < Int128(w) and (len(ks) == 0 or ks[len(ks) - 1] != k):
            ks.append(k)
    return ks^


def amounts(w: UInt32) -> List[Int128]:
    """The shift amounts of a test, read as signed: those of `in_range`,
    `N`, `N + 1` and the boundary values. At `i1`, `false` and `true`."""
    if w == 1:
        return boundaries(1)
    var n = Int128(w)
    var ks = in_range(w)
    var more: List[Int128] = [n, n + 1]
    more.extend(boundaries(w))
    for k in more:
        if k not in ks:
            ks.append(k)
    return ks^


def check(
    exe: String,
    w: UInt32,
    op: String,
    f: String,
    args: List[Int128],
    a: Int128,
    b: Int128,
) raises:
    """Runs the function `f` of `exe` on `args`, values of `iW`, and checks
    that it gives `op` of `a` and `b`: the exact result, or any value of
    the type where that is poison."""
    var all: List[String] = [f]
    for v in args:
        all.append(spell(w, v))
    if case .Some(r) = exact(w, op, a, b):
        expect(exe, all, [spell(w, r)])
    else:
        expect_any(exe, all, w)


def bitwise_runs_at_every_width(op: String) raises:
    """Builds `@OP(%a: iW, %b: iW) -> iW` at each width, and runs it on
    every pair of boundary values."""
    for w in one_register():
        var t = String("i", w)
        var line = String("%r: ", t, " = ", op, " %a, %b")
        var params = String("%a: ", t, ", %b: ", t)
        var f = func(op, params, t, [line, "ret %r"])
        var exe = build(String("bitwise-", op, "-", w), module([f]))
        for a in boundaries(w):
            for b in boundaries(w):
                check(exe, w, op, String("@", op), [a, b], a, b)


def shift_runs_at_every_width(op: String) raises:
    """Builds, at each width, `@OP(%a: iW, %n: iW) -> iW` and `@sum(%x, %y,
    %u, %v)`, which shifts `x + y` by `u + v`. Runs `@OP` on each boundary
    value by each of `amounts`, and `@sum` on every pair of boundary
    values by each of `in_range`, made as `min + (min + k)`: a sum that
    wraps, so that below `i64` its bits above `N` are not an extension of
    its value. They are all ones at `i8` to `i32`, where the runtime
    sign-extends arguments, and the sum is 2 at `i1`, where `true` is 1.
    """
    var poison = 0
    for w in one_register():
        var t = String("i", w)
        var line = String("%r: ", t, " = ", op, " %a, %n")
        var plain = func(
            op, String("%a: ", t, ", %n: ", t), t, [line, "ret %r"]
        )
        var sum = func(
            "sum",
            String("%x: ", t, ", %y: ", t, ", %u: ", t, ", %v: ", t),
            t,
            [
                String("%a: ", t, " = add %x, %y"),
                String("%n: ", t, " = add %u, %v"),
                line,
                "ret %r",
            ],
        )
        var exe = build(String("shift-", op, "-", w), module([plain, sum]))
        for a in boundaries(w):
            for n in amounts(w):
                if not exact(w, op, a, n):
                    poison += 1
                check(exe, w, op, String("@", op), [a, n], a, n)
        var min = Int128(0) - (Int128(1) << Int128(w - 1))
        for x in boundaries(w):
            for y in boundaries(w):
                for k in in_range(w):
                    var args: List[Int128] = [x, y, min, wrap(w, min + k)]
                    check(exe, w, op, "@sum", args, wrap(w, x + y), k)
    assert_true(poison > 0, String("no amount of N or more for ", op))


def test_and_runs_at_every_width() raises:
    bitwise_runs_at_every_width("and")


def test_or_runs_at_every_width() raises:
    bitwise_runs_at_every_width("or")


def test_xor_runs_at_every_width() raises:
    bitwise_runs_at_every_width("xor")


def test_shl_runs_at_every_width() raises:
    shift_runs_at_every_width("shl")


def test_lshr_runs_at_every_width() raises:
    shift_runs_at_every_width("lshr")


def test_ashr_runs_at_every_width() raises:
    shift_runs_at_every_width("ashr")


@fieldwise_init
struct Rule(Copyable, Movable):
    """One `#guard` of `lean/Koan/Core/Bitwise.lean`: `op` on `a` and `b`
    at `iW` gives `r`, or poison where `r` is nothing."""

    var w: UInt32
    var op: String
    var a: Int128
    var b: Int128
    var r: Optional[Int128]


def test_the_rules_agree_with_lean() raises:
    # `#guard`s of `lean/Koan/Core/Bitwise.lean` (#67), as signed values.
    var min8 = Int128(-128)
    var max8 = Int128(127)
    var min64 = Int128(Int64.min)
    var max64 = Int128(Int64.max)
    var none = Optional[Int128]()
    var rules: List[Rule] = [
        Rule(1, "and", -1, -1, Int128(-1)),
        Rule(1, "and", -1, 0, Int128(0)),
        Rule(1, "or", 0, -1, Int128(-1)),
        Rule(1, "xor", -1, -1, Int128(0)),
        Rule(1, "shl", -1, 0, Int128(-1)),
        Rule(1, "lshr", -1, -1, none),
        Rule(1, "ashr", 0, -1, none),
        Rule(8, "and", -1, min8, min8),
        Rule(8, "or", min8, max8, Int128(-1)),
        Rule(8, "xor", max8, 1, Int128(126)),
        Rule(8, "shl", 1, 7, min8),
        Rule(8, "shl", -1, 7, min8),
        Rule(8, "shl", max8, 1, Int128(-2)),
        Rule(8, "lshr", min8, 7, Int128(1)),
        Rule(8, "lshr", -1, 1, max8),
        Rule(8, "ashr", min8, 7, Int128(-1)),
        Rule(8, "ashr", min8, 1, Int128(-64)),
        Rule(8, "ashr", max8, 7, Int128(0)),
        Rule(8, "shl", 1, 8, none),
        Rule(8, "lshr", -1, 9, none),
        Rule(8, "ashr", 0, min8, none),
        Rule(8, "shl", 1, -1, none),
        Rule(64, "and", min64, -1, min64),
        Rule(64, "xor", max64, -1, min64),
        Rule(64, "shl", 1, 63, min64),
        Rule(64, "shl", min64, 1, Int128(0)),
        Rule(64, "lshr", -1, 63, Int128(1)),
        Rule(64, "ashr", min64, 63, Int128(-1)),
        Rule(64, "ashr", max64, 62, Int128(1)),
        Rule(64, "shl", 1, 64, none),
        Rule(64, "lshr", 1, min64, none),
        Rule(64, "ashr", 1, -1, none),
    ]
    for g in rules:
        var got = exact(g.w, g.op, g.a, g.b)
        assert_true(
            got == g.r,
            String(
                opt(got),
                " != ",
                opt(g.r),
                ": ",
                g.op,
                " ",
                g.a,
                " ",
                g.b,
                " at i",
                g.w,
            ),
        )


def test_xor_of_a_frozen_shift_by_n_is_zero() raises:
    # `%p` is poison, `%f` one value of the type, and `f ^ f` is `0`.
    for w in one_register():
        var t = String("i", w)
        var n = spell(w, Int128(-1) if w == 1 else Int128(w))
        var f = func(
            "f",
            String("%a: ", t),
            t,
            [
                String("%n: ", t, " = const ", n),
                String("%p: ", t, " = shl %a, %n"),
                String("%f: ", t, " = freeze %p"),
                String("%r: ", t, " = xor %f, %f"),
                "ret %r",
            ],
        )
        var exe = build(String("frozen-shift-", w), module([f]))
        for a in boundaries(w):
            expect(exe, ["@f", spell(w, a)], [spell(w, 0)])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
