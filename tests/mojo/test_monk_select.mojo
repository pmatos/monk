"""`select`, run natively at every width the backend lowers (pmatos/funk#16): with
each condition on every pair of boundary values, with a condition that an
`icmp` computed, and with a condition whose slot holds bits above bit 0,
which `select` must not read
(`docs/decisions/x86-64-backend.md#values-and-widths`,
`docs/decisions/x86-64-backend-lowering.md#select`). A poison condition, or
a poison value that `select` chooses, gives poison, which any value
refines (ADR-2026-10-29-2008); a poison value that it does not choose does
not matter. The port of funk's `crates/funk/tests/select.rs`.
"""

from std.testing import TestSuite, assert_equal

from monk_ir.dialects.core.compare import predicates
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
from monk_common_a import i1, opt, order


def select(
    c: Optional[Bool], a: Optional[Int128], b: Optional[Int128]
) -> Optional[Int128]:
    """`select` on `c`, `a` and `b`, each nothing where it is poison
    (`selectValues` in `lean/Koan/Core/Compare.lean`, #77)."""
    if case .Some(cond) = c:
        return a if cond else b
    return None


def check(
    exe: String,
    w: UInt32,
    name: String,
    args: List[String],
    r: Optional[Int128],
) raises:
    """Runs `@name` of `exe` on `args` and checks that it gives `r`, a
    value of `iW`, or any value of the type where `r` is poison."""
    var all: List[String] = [String("@", name)]
    all.extend(args.copy())
    if case .Some(v) = r:
        expect(exe, all, [spell(w, v)])
    else:
        expect_any(exe, all, w)


def function(
    name: String, params: String, w: UInt32, ops: List[String]
) -> String:
    """The text of `@name(params) -> iW` with the ops `ops`, then `ret %r`."""
    var body = ops.copy()
    body.append("ret %r")
    return func(name, params, String("i", w), body)


def test_select_chooses_by_its_condition_at_every_width() raises:
    for w in one_register():
        var t = String("i", w)
        var line = String("%r: ", t, " = select %c, %a, %b")
        var f = function(
            "sel", String("%c: i1, %a: ", t, ", %b: ", t), w, [line]
        )
        var exe = build(String("select-", w), module([f]))
        for c in [False, True]:
            for a in boundaries(w):
                for b in boundaries(w):
                    var args: List[String] = [i1(c), spell(w, a), spell(w, b)]
                    check(exe, w, "sel", args, select(c, a, b))


def test_a_condition_that_icmp_computed_chooses() raises:
    # `select (icmp p %a, %b), %a, %b`, as a minimum or a maximum is
    # written, with each predicate.
    for w in one_register():
        var t = String("i", w)
        var funcs = List[String]()
        for p in predicates():
            var ops: List[String] = [
                String("%c: i1 = icmp ", p, " %a, %b"),
                String("%r: ", t, " = select %c, %a, %b"),
            ]
            funcs.append(function(p, String("%a: ", t, ", %b: ", t), w, ops))
        var exe = build(String("select-icmp-", w), module(funcs))
        var m = Int128(1) << Int128(w)
        for a in boundaries(w):
            for b in boundaries(w):
                var s = order(a, b)
                var u = order(a % m, b % m)
                var conds: List[Bool] = [
                    s == 0,
                    s != 0,
                    s < 0,
                    s <= 0,
                    s > 0,
                    s >= 0,
                    u < 0,
                    u <= 0,
                    u > 0,
                    u >= 0,
                ]
                var preds = predicates()
                for i in range(len(preds)):
                    var args: List[String] = [spell(w, a), spell(w, b)]
                    check(exe, w, preds[i], args, select(conds[i], a, b))


def test_select_reads_only_bit_0_of_its_condition() raises:
    # `@sum` adds two `i1`: `true + true` leaves 2 in the slot, which is
    # `false` with bit 1 set. `@low` truncates an `iK` to its bit 0, a
    # copy, so the bits above stay: 2, -2 and the signed minimum are
    # `false` with bits set above bit 0, and 3, -1 and the signed maximum
    # are `true`.
    var ks: List[UInt32] = [8, 16, 32, 64]
    for w in one_register():
        var t = String("i", w)
        var line = String("%r: ", t, " = select %c, %a, %b")
        var sum = function(
            "sum",
            String("%x: i1, %y: i1, %a: ", t, ", %b: ", t),
            w,
            ["%c: i1 = add %x, %y", line],
        )
        var funcs: List[String] = [sum]
        for k in ks:
            var ops: List[String] = ["%c: i1 = trunc %k", line]
            var params = String("%k: i", k, ", %a: ", t, ", %b: ", t)
            funcs.append(function(String("low", k), params, w, ops))
        var exe = build(String("select-bit0-", w), module(funcs))
        for a in boundaries(w):
            for b in boundaries(w):
                if b == a:
                    continue
                var arm_a = spell(w, a)
                var arm_b = spell(w, b)
                for x in [True, False]:
                    for y in [True, False]:
                        var args: List[String] = [i1(x), i1(y), arm_a, arm_b]
                        check(exe, w, "sum", args, select(x != y, a, b))
                for k in ks:
                    var min = Int128(0) - (Int128(1) << Int128(k - 1))
                    var max = (Int128(1) << Int128(k - 1)) - 1
                    var vs: List[Int128] = [2, -2, min, 0, 3, -1, max, 1]
                    for v in vs:
                        var args: List[String] = [spell(k, v), arm_a, arm_b]
                        var r = select(v & 1 == 1, a, b)
                        check(exe, w, String("low", k), args, r)


def test_values_that_a_wrapping_add_computed_are_chosen_by_their_low_bits() raises:
    # `%a` and `%b` are sums that wrap, so their slots hold other bits
    # above `N` than an argument's; the result is the chosen sum's value.
    for w in one_register():
        var t = String("i", w)
        var ops: List[String] = [
            String("%a: ", t, " = add %x, %y"),
            String("%b: ", t, " = add %u, %v"),
            String("%r: ", t, " = select %c, %a, %b"),
        ]
        var params = String(
            "%c: i1, %x: ", t, ", %y: ", t, ", %u: ", t, ", %v: ", t
        )
        var exe = build(
            String("select-sum-", w), module([function("f", params, w, ops)])
        )
        var min = Int128(0) - (Int128(1) << Int128(w - 1))
        var max = -min - 1
        var sums: List[Tuple[Int128, Int128]] = [
            (max, max),
            (min, min),
            (max, Int128(-1)),
            (min, Int128(-1)),
            (Int128(-1), Int128(-1)),
        ]
        for c in [False, True]:
            for xy in sums:
                for uv in sums:
                    var args: List[String] = [
                        i1(c),
                        spell(w, xy[0]),
                        spell(w, xy[1]),
                        spell(w, uv[0]),
                        spell(w, uv[1]),
                    ]
                    var a = wrap(w, xy[0] + xy[1])
                    var b = wrap(w, uv[0] + uv[1])
                    check(exe, w, "f", args, select(c, a, b))


def test_poison_matters_only_in_the_condition_and_the_chosen_value() raises:
    # `%p` and `%q` shift by `N`, so they are poison (at `i1`, by `true`,
    # which is 1), and so is `%k`, which compares `%p`. `@first` and
    # `@second` choose between a value and poison, `@cond` and `@cmp`
    # choose on a poison condition, and `@both` chooses poison either way.
    var names: List[String] = ["first", "second", "cond", "cmp", "both"]
    var rs: List[String] = [
        "select %c, %b, %p",
        "select %c, %p, %b",
        "select %q, %a, %b",
        "select %k, %a, %b",
        "select %c, %p, %p",
    ]
    for w in one_register():
        var t = String("i", w)
        var n = spell(w, Int128(-1) if w == 1 else Int128(w))
        var params = String("%c: i1, %a: ", t, ", %b: ", t)
        var funcs = List[String]()
        for i in range(len(names)):
            var head: List[String] = [
                String("%n: ", t, " = const ", n),
                String("%p: ", t, " = shl %a, %n"),
                "%one: i1 = const true",
                "%q: i1 = shl %c, %one",
                "%k: i1 = icmp eq %p, %p",
                String("%r: ", t, " = ", rs[i]),
            ]
            funcs.append(function(names[i], params, w, head))
        var exe = build(String("select-poison-", w), module(funcs))
        var none = Optional[Int128](None)
        for c in [False, True]:
            for a in boundaries(w):
                for b in boundaries(w):
                    var args: List[String] = [i1(c), spell(w, a), spell(w, b)]
                    var results: List[Optional[Int128]] = [
                        select(c, b, none),
                        select(c, none, b),
                        select(None, a, b),
                        select(None, a, b),
                        select(c, none, none),
                    ]
                    for i in range(len(names)):
                        check(exe, w, names[i], args, results[i])


@fieldwise_init
struct Guard(Copyable, Movable):
    """One `#guard` of `selectValues`: its condition, values and result."""

    var c: Optional[Bool]
    var a: Optional[Int128]
    var b: Optional[Int128]
    var r: Optional[Int128]


def test_the_model_agrees_with_lean() raises:
    # The `#guard`s of `selectValues` in `lean/Koan/Core/Compare.lean`
    # (#77), as signed values.
    var min7 = Int128(-64)
    var max7 = Int128(63)
    var min64 = Int128(Int64.min)
    var max64 = Int128(Int64.max)
    var max33 = (Int128(1) << 32) - 1
    var t = Optional[Bool](True)
    var f = Optional[Bool](False)
    var nb = Optional[Bool](None)
    var n = Optional[Int128](None)
    var guards: List[Guard] = [
        Guard(t, Int128(0), Int128(-1), Int128(0)),
        Guard(f, Int128(0), Int128(-1), Int128(-1)),
        Guard(t, min7, max7, min7),
        Guard(f, min7, max7, max7),
        Guard(t, Int128(-1), Int128(1), Int128(-1)),
        Guard(f, Int128(-1), Int128(1), Int128(1)),
        Guard(t, max33, Int128(0), max33),
        Guard(f, max64, min64, min64),
        Guard(t, Int128.min, Int128(-1), Int128.min),
        Guard(nb, Int128(7), Int128(7), n),
        Guard(nb, n, n, n),
        Guard(t, Int128(7), n, Int128(7)),
        Guard(f, n, min64, min64),
        Guard(t, Int128(-1), n, Int128(-1)),
        Guard(t, n, Int128(7), n),
        Guard(f, Int128(7), n, n),
        Guard(t, n, n, n),
    ]
    for g in guards:
        var shown_c = "None"
        if case .Some(c) = g.c:
            shown_c = String("Some(", c, ")")
        assert_equal(
            opt(select(g.c, g.a, g.b)),
            opt(g.r),
            String(shown_c, " ", opt(g.a), " ", opt(g.b)),
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
