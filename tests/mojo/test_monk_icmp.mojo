"""`icmp` with each of its ten predicates, run natively at every width the
backend lowers (pmatos/funk#16), on every pair of boundary values, among them pairs
that are in one order read as signed and in the other read as unsigned. A
value of `iN` is the low `N` bits of its slot, and the bits above are
unspecified (`docs/decisions/x86-64-backend.md#values-and-widths`), so each
predicate also runs on operands that a wrapping `add` or a `shl` computed,
whose slots hold other bits above `N` than an argument's. A poison operand
gives a poison `i1`, which any value refines (ADR-2026-10-29-2008). The
port of funk's `crates/funk/tests/icmp.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_true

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
from monk_common_a import i1, order


def holds(w: UInt32, p: String, a: Int128, b: Int128) raises -> Bool:
    """Whether `p` holds of `a` and `b`, two values of `iW` read as
    signed (`Pred.holds` in `lean/Koan/Core/Compare.lean`, #77). `W` is at
    most 64."""
    var m = Int128(1) << Int128(w)
    var s = order(a, b)
    var u = order(a % m, b % m)
    if p == "eq":
        return a == b
    if p == "ne":
        return a != b
    if p == "slt":
        return s < 0
    if p == "sle":
        return s <= 0
    if p == "sgt":
        return s > 0
    if p == "sge":
        return s >= 0
    if p == "ult":
        return u < 0
    if p == "ule":
        return u <= 0
    if p == "ugt":
        return u > 0
    if p == "uge":
        return u >= 0
    raise Error("no predicate ", p)


def check(
    exe: String,
    w: UInt32,
    name: String,
    args: List[Int128],
    p: String,
    a: Int128,
    b: Int128,
) raises:
    """Runs `@name` of `exe` on `args`, values of `iW`, and checks that it
    gives whether `p` holds of `a` and `b`."""
    var all: List[String] = [String("@", name)]
    for v in args:
        all.append(spell(w, v))
    expect(exe, all, [i1(holds(w, p, a, b))])


def test_every_predicate_runs_at_every_width_on_the_boundary_values() raises:
    var apart = 0
    for w in one_register():
        var t = String("i", w)
        var funcs = List[String]()
        for p in predicates():
            var line = String("%r: i1 = icmp ", p, " %a, %b")
            var params = String("%a: ", t, ", %b: ", t)
            funcs.append(func(p, params, "i1", [line, "ret %r"]))
        var exe = build(String("icmp-", w), module(funcs))
        for a in boundaries(w):
            for b in boundaries(w):
                if holds(w, "slt", a, b) != holds(w, "ult", a, b):
                    apart += 1
                for p in predicates():
                    check(exe, w, p, [a, b], p, a, b)
    # At each width, pairs such as (-1, 0) are in one order read as signed
    # and in the other read as unsigned.
    assert_true(apart >= 2 * len(one_register()), String(apart))


def computed(w: UInt32, op: String) -> List[Tuple[Int128, Int128, Int128]]:
    """The operands of a test at `iW`, each as two arguments and what the
    op that combines them gives. `add` of the first pairs wraps: at `i8` to
    `i32`, where arguments arrive sign-extended, its slot holds zeros above
    a set top bit or ones above a clear one; at `i1`, where `true` is 1,
    `true + true` is 2. `shl` by `N - 1` or by 1 moves a bit into the top
    bit, or out of it, with no change above `N`."""
    var b = boundaries(w)
    if len(b) != 5:
        if op == "add":
            return [
                (Int128(-1), Int128(-1), Int128(0)),
                (Int128(-1), Int128(0), Int128(-1)),
                (Int128(0), Int128(0), Int128(0)),
            ]
        return [
            (Int128(-1), Int128(0), Int128(-1)),
            (Int128(0), Int128(0), Int128(0)),
        ]
    var zero = b[0]
    var one = b[1]
    var minus = b[2]
    var min = b[3]
    var max = b[4]
    var pairs: List[Tuple[Int128, Int128]]
    if op == "add":
        pairs = [
            (max, one),
            (min, minus),
            (minus, minus),
            (max, max),
            (min, min),
            (one, one),
            (zero, zero),
        ]
    else:
        pairs = [
            (one, Int128(w) - 1),
            (max, one),
            (min, one),
            (minus, one),
            (one, zero),
        ]
    var res = List[Tuple[Int128, Int128, Int128]]()
    for p in pairs:
        var x = p[0]
        var y = p[1]
        var gives = wrap(w, x + y) if op == "add" else wrap(w, x << y)
        res.append((x, y, gives))
    return res^


def computed_operands_run_at_every_width(op: String) raises:
    """Builds, at each width, `@P(%x, %y, %u, %v) -> i1` for each predicate
    `P`, which compares `op %x, %y` with `op %u, %v`, and runs it on every
    pair of `computed` operands."""
    for w in one_register():
        var t = String("i", w)
        var funcs = List[String]()
        for p in predicates():
            var params = String(
                "%x: ", t, ", %y: ", t, ", %u: ", t, ", %v: ", t
            )
            var ops: List[String] = [
                String("%a: ", t, " = ", op, " %x, %y"),
                String("%b: ", t, " = ", op, " %u, %v"),
                String("%r: i1 = icmp ", p, " %a, %b"),
                "ret %r",
            ]
            funcs.append(func(p, params, "i1", ops))
        var exe = build(String("icmp-", op, "-", w), module(funcs))
        for xya in computed(w, op):
            for uvb in computed(w, op):
                for p in predicates():
                    var args: List[Int128] = [xya[0], xya[1], uvb[0], uvb[1]]
                    check(exe, w, p, args, p, xya[2], uvb[2])


def test_operands_that_a_wrapping_add_computed_compare_by_their_low_bits() raises:
    computed_operands_run_at_every_width("add")


def test_operands_that_a_shl_computed_compare_by_their_low_bits() raises:
    computed_operands_run_at_every_width("shl")


def test_a_poison_operand_gives_any_i1() raises:
    # `%p` shifts by `N`, so it is poison (at `i1`, by `true`, which is 1).
    var sides: List[String] = ["l", "r", "b"]
    var operands: List[String] = ["%p, %a", "%a, %p", "%p, %p"]
    for w in one_register():
        var t = String("i", w)
        var n = spell(w, Int128(-1) if w == 1 else Int128(w))
        var funcs = List[String]()
        for p in predicates():
            for i in range(3):
                var ops: List[String] = [
                    String("%n: ", t, " = const ", n),
                    String("%p: ", t, " = shl %a, %n"),
                    String("%r: i1 = icmp ", p, " ", operands[i]),
                    "ret %r",
                ]
                var name = String(p, "_", sides[i])
                funcs.append(func(name, String("%a: ", t), "i1", ops))
        var exe = build(String("icmp-poison-", w), module(funcs))
        for p in predicates():
            for side in sides:
                for a in boundaries(w):
                    var args: List[String] = [
                        String("@", p, "_", side),
                        spell(w, a),
                    ]
                    expect_any(exe, args, 1)


def pred_results(s: Int, u: Int) -> List[Bool]:
    """What the ten predicates give, in the order of `predicates`, on two
    values in the order `s` read as signed and `u` read as unsigned
    (`predResults` in `lean/Koan/Core/Compare.lean`, #77)."""
    return [
        s == 0,
        s != 0,
        s == -1,
        s != 1,
        s == 1,
        s != -1,
        u == -1,
        u != 1,
        u == 1,
        u != -1,
    ]


def bools(xs: List[Bool]) -> String:
    """`xs` as Rust's `{:?}` writes them."""
    var parts = List[String]()
    for x in xs:
        parts.append("true" if x else "false")
    return String("[", String(", ").join(parts), "]")


def agrees(w: UInt32, a: Int128, b: Int128, s: Int, u: Int) raises:
    var got = List[Bool]()
    for p in predicates():
        got.append(holds(w, p, a, b))
    assert_equal(
        bools(got), bools(pred_results(s, u)), String(a, " ", b, " at i", w)
    )


def test_the_model_agrees_with_lean() raises:
    # The `#guard`s of `lean/Koan/Core/Compare.lean` (#77), as signed
    # values: `boundaryPairs` at `i7`, `i8`, `i33` and `i64`, and the
    # pairs at `i1`.
    comptime L = -1
    comptime E = 0
    comptime G = 1
    var ws: List[UInt32] = [7, 8, 33, 64]
    for w in ws:
        var min = Int128(0) - (Int128(1) << Int128(w - 1))
        var max = (Int128(1) << Int128(w - 1)) - 1
        var cases: List[Tuple[Int128, Int128, Int, Int]] = [
            (Int128(0), Int128(0), E, E),
            (Int128(0), Int128(1), L, L),
            (Int128(1), Int128(0), G, G),
            (Int128(-1), Int128(0), L, G),
            (Int128(0), Int128(-1), G, L),
            (Int128(-1), Int128(1), L, G),
            (Int128(-1), Int128(-1), E, E),
            (min, max, L, G),
            (max, min, G, L),
            (min, Int128(0), L, G),
            (max, Int128(-1), G, L),
            (min, Int128(-1), L, L),
            (Int128(1), max, L, L),
            (min, min, E, E),
        ]
        for c in cases:
            agrees(w, c[0], c[1], c[2], c[3])
    # At `i1`, `true` is -1 read as signed and 1 read as unsigned.
    agrees(1, -1, 0, L, G)
    agrees(1, 0, -1, G, L)
    agrees(1, -1, -1, E, E)
    agrees(1, 0, 0, E, E)
    # At `i8`, -1 is less than 1 read as signed and greater read as
    # unsigned.
    assert_true(
        holds(8, "slt", -1, 1)
        and not holds(8, "ult", -1, 1)
        and holds(8, "ugt", -1, 1)
    )
    assert_true(holds(8, "eq", 5, 5))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
