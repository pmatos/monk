"""`add`, `sub` and `mul` with each set of their flags, and `freeze`, run
natively at every width the backend lowers, on every pair of boundary values
(pmatos/funk#14): the port of funk's `crates/funk/tests/arith.rs`. Where a flag is
broken the result is poison, which any value refines (ADR-2026-10-29-2008),
so there a test asks only for a value of the type; everywhere else it asks
for the exact result, wrapped. A frozen value is one value: every use of it
sees the same bits.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.arith import wrap_flag_sets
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


def checked_mul(a: Int128, b: Int128) -> Optional[Int128]:
    """`a * b`, or nothing if it does not fit an `i128`."""
    var min = Int128(1) << 127
    if (a == -1 and b == min) or (b == -1 and a == min):
        return None
    var r = a * b
    if a != 0 and r // a != b:
        return None
    return r


def exact(op: String, a: Int128, b: Int128) raises -> Optional[Int128]:
    """The exact result of `op` on `a` and `b`, or nothing if it does not
    fit an `i128`."""
    if op == "add":
        var r = a + b
        if (a >= 0) == (b >= 0) and (r >= 0) != (a >= 0):
            return None
        return r
    if op == "sub":
        var r = a - b
        if (a >= 0) != (b >= 0) and (r >= 0) != (a >= 0):
            return None
        return r
    if op == "mul":
        return checked_mul(a, b)
    raise Error("no op ", op)


def fits(x: Optional[Int128], lo: Int128, m: Int128) -> Bool:
    """Whether `x` is a value in `lo ..< lo + m`."""
    if case .Some(v) = x:
        return lo <= v and v < lo + m
    return False


def breaks(
    w: UInt32, op: String, flags: List[String], a: Int128, b: Int128
) raises -> Bool:
    """Whether `op` with `flags` breaks a flag on `a` and `b`, two values
    of `iW` read as signed, so that its result is poison."""
    var m = Int128(1) << Int128(w)
    var nuw = not fits(exact(op, a % m, b % m), 0, m)
    var nsw = not fits(exact(op, a, b), (Int128(0) - m) // 2, m)
    return ("nuw" in flags and nuw) or ("nsw" in flags and nsw)


def joined(op: String, flags: List[String], sep: String) -> String:
    """`op` and its flags, joined by `sep`: `add nuw nsw` or `add_nuw_nsw`."""
    var words: List[String] = [op]
    words.extend(flags.copy())
    return sep.join(words)


def runs_at_every_width(op: String) raises:
    """Builds `@OP(%a: iW, %b: iW) -> iW` with each set of flags at each
    width, and runs each function on every pair of boundary values."""
    var poison = 0
    for w in one_register():
        var t = String("i", w)
        var funcs = List[String]()
        for fs in wrap_flag_sets():
            var line = String("%r: ", t, " = ", joined(op, fs, " "), " %a, %b")
            var params = String("%a: ", t, ", %b: ", t)
            funcs.append(func(joined(op, fs, "_"), params, t, [line, "ret %r"]))
        var exe = build(String("arith-", op, "-", w), module(funcs))
        for a in boundaries(w):
            for b in boundaries(w):
                var sa = spell(w, a)
                var sb = spell(w, b)
                for fs in wrap_flag_sets():
                    var args: List[String] = [
                        String("@", joined(op, fs, "_")),
                        sa,
                        sb,
                    ]
                    if breaks(w, op, fs, a, b):
                        poison += 1
                        expect_any(exe, args, w)
                    else:
                        guard case .Some(r) = exact(op, a, b) else:
                            raise Error("signed values of 64 bits at most")
                        expect(exe, args, [spell(w, wrap(w, r))])
    assert_true(poison > 0, String("no boundary values break a flag of ", op))


def test_add_with_each_set_of_flags_runs_at_every_width() raises:
    runs_at_every_width("add")


def test_sub_with_each_set_of_flags_runs_at_every_width() raises:
    runs_at_every_width("sub")


def test_mul_with_each_set_of_flags_runs_at_every_width() raises:
    runs_at_every_width("mul")


@fieldwise_init
struct Guard(Copyable, Movable):
    """One `#guard` of `lean/Koan/Core/Wrap.lean`: whether `op` with
    `flags` on `a` and `b` at `iW` is poison."""

    var w: UInt32
    var op: String
    var flags: String
    var a: Int128
    var b: Int128
    var poison: Bool


def test_the_flags_break_where_lean_says_they_do() raises:
    # `#guard`s of `lean/Koan/Core/Wrap.lean` (#64), as signed values.
    var i64_min = Int128(Int64.min)
    var i64_max = Int128(Int64.max)
    var guards: List[Guard] = [
        Guard(8, "add", "nuw", -56, 55, False),
        Guard(8, "add", "nuw", -56, 56, True),
        Guard(8, "add", "nsw", -56, 56, False),
        Guard(8, "add", "nsw", 127, 1, True),
        Guard(8, "add", "nsw", -128, -1, True),
        Guard(8, "sub", "nuw", 1, 2, True),
        Guard(8, "sub", "nsw", 1, 2, False),
        Guard(8, "sub", "nsw", -128, 1, True),
        Guard(8, "sub", "nuw", -1, -128, False),
        Guard(8, "mul", "nuw", 16, 16, True),
        Guard(8, "mul", "nsw", 16, 8, True),
        Guard(8, "mul", "nsw", -16, 8, False),
        Guard(8, "mul", "nuw", -16, 8, True),
        Guard(1, "add", "nsw", -1, -1, True),
        Guard(1, "add", "nuw", -1, -1, True),
        Guard(1, "add", "nsw", -1, 0, False),
        Guard(1, "sub", "nsw", 0, -1, True),
        Guard(1, "sub", "nsw", -1, 0, False),
        Guard(1, "sub", "nuw", 0, -1, True),
        Guard(1, "mul", "nsw", -1, -1, True),
        Guard(1, "mul", "nuw", -1, -1, False),
        Guard(64, "sub", "nsw", 0, i64_min, True),
        Guard(64, "mul", "nsw", i64_min, -1, True),
        Guard(64, "mul", "nsw", i64_max, -1, False),
    ]
    for g in guards:
        assert_equal(
            breaks(g.w, g.op, [g.flags], g.a, g.b),
            g.poison,
            String(g.op, " ", g.flags, " ", g.a, " ", g.b, " at i", g.w),
        )


def typed(s: String, t: String) -> String:
    """`s` with each `T` replaced by the type `t`."""
    return s.replace("T", t)


def test_freeze_keeps_a_value_and_gives_poison_one_value_for_every_use() raises:
    for w in one_register():
        var t = String("i", w)
        var params = String("%a: ", t, ", %b: ", t)
        var one = String("%one: ", t, " = const ", spell(w, 1))
        var funcs: List[String] = [
            func("keep", params, t, [typed("%f: T = freeze %a", t), "ret %f"]),
            # `%p` is poison where `a + b` wraps, read as unsigned.
            func(
                "same",
                params,
                t,
                [
                    typed("%p: T = add nuw %a, %b", t),
                    typed("%f: T = freeze %p", t),
                    typed("%d: T = sub %f, %f", t),
                    "ret %d",
                ],
            ),
            # `%p` is poison where `a * b` overflows, read as signed;
            # `f + f` and `f * 2` agree only if both see the same `f`.
            func(
                "twice",
                params,
                t,
                [
                    typed("%p: T = mul nsw %a, %b", t),
                    typed("%f: T = freeze %p", t),
                    typed("%s: T = add %f, %f", t),
                    one,
                    typed("%two: T = add %one, %one", t),
                    typed("%m: T = mul %f, %two", t),
                    typed("%d: T = sub %s, %m", t),
                    "ret %d",
                ],
            ),
            func(
                "frozen",
                params,
                t,
                [
                    typed("%p: T = add nsw %a, %b", t),
                    typed("%f: T = freeze %p", t),
                    "ret %f",
                ],
            ),
        ]
        var exe = build(String("freeze-", w), module(funcs))
        var zero = spell(w, 0)
        for a in boundaries(w):
            for b in boundaries(w):
                var sa = spell(w, a)
                var sb = spell(w, b)
                expect(exe, ["@keep", sa, sb], [sa])
                expect(exe, ["@same", sa, sb], [zero])
                expect(exe, ["@twice", sa, sb], [zero])
                if breaks(w, "add", ["nsw"], a, b):
                    expect_any(exe, ["@frozen", sa, sb], w)
                else:
                    expect(exe, ["@frozen", sa, sb], [spell(w, wrap(w, a + b))])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
