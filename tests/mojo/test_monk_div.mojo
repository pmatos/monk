"""`sdiv` and `udiv` with and without `exact`, `srem` and `urem`, run
natively at every width the backend lowers (pmatos/funk#18), on dividends and divisors
of both signs and the boundary values: the port of funk's
`crates/funk/tests/div.rs`. A run whose result is UB in the spec, a zero
divisor or the signed minimum divided by `-1`, is skipped: native code may
do anything there (`docs/decisions/x86-64-backend-lowering.md#division`).
Where `exact` is broken the result is poison, which any value refines
(ADR-2026-10-29-2008), so there a test asks only for a value of the type.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.div import division_ops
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
from monk_common_b import tdiv, trem

comptime VALUE = 0
comptime POISON = 1
comptime UB = 2


@fieldwise_init
struct Ends(Copyable, Equatable, Movable, Writable):
    """How an op ends on two values (`divEv` in `lean/Koan/Core/Div.lean`):
    with a value, read as signed; with poison, where `exact` is broken; or
    with immediate UB."""

    var kind: Int
    """`VALUE`, `POISON` or `UB`."""
    var value: Int128
    """The value, where the kind is `VALUE`."""

    @staticmethod
    def of(v: Int128) -> Self:
        """Ends with the value `v`."""
        return Self(VALUE, v)

    @staticmethod
    def poison() -> Self:
        """Ends with poison."""
        return Self(POISON, 0)

    @staticmethod
    def ub() -> Self:
        """Ends with immediate UB."""
        return Self(UB, 0)

    def __eq__(self, other: Self) -> Bool:
        return self.kind == other.kind and (
            self.kind != VALUE or self.value == other.value
        )

    def write_to(self, mut writer: Some[Writer]):
        if self.kind == VALUE:
            writer.write("Value(", self.value, ")")
        elif self.kind == POISON:
            writer.write("Poison")
        else:
            writer.write("Ub")


def divide(w: UInt32, op: String, exact: Bool, a: Int128, b: Int128) -> Ends:
    """How `op`, with `exact` if set, ends on `a` and `b`, two values of
    `iW` read as signed. `W` is at most 64."""
    var m = Int128(1) << Int128(w)
    var is_signed = op.startswith("s")
    if b == 0 or (is_signed and a == (0 - m) // 2 and b == -1):
        return Ends.ub()
    var x = a
    var y = b
    if not is_signed:
        x = a % m
        y = b % m
    # Rust's `/` rounds towards zero, and `%` takes the dividend's sign.
    var q = tdiv(x, y)
    var r = trem(x, y)
    if op == "sdiv" or op == "udiv":
        if exact and r != 0:
            return Ends.poison()
        return Ends.of(wrap(w, q))
    return Ends.of(wrap(w, r))


@fieldwise_init
struct Spelling(Copyable, Movable):
    """An op with a set of its flags, as the text writes it and as a
    function's name: (`sdiv exact`, `sdiv_exact`, `sdiv`, true)."""

    var text: String
    var name: String
    var op: String
    var exact: Bool


def spellings() -> List[Spelling]:
    """Each op with each set of its flags."""
    var all = List[Spelling]()
    for entry in division_ops():
        var op = entry[0]
        all.append(Spelling(op, op, op, False))
        if entry[1]:
            all.append(
                Spelling(String(op, " exact"), String(op, "_exact"), op, True)
            )
    return all^


def check(
    exe: String, w: UInt32, name: String, args: List[String], ends: Ends
) raises -> Bool:
    """Runs `@name` of `exe` on `args` and checks what it gives against
    `ends`. Returns whether the result is poison."""
    var all: List[String] = [String("@", name)]
    all.extend(args.copy())
    if ends.kind == VALUE:
        expect(exe, all, [spell(w, ends.value)])
    elif ends.kind == POISON:
        expect_any(exe, all, w)
    else:
        raise Error(
            name,
            " ",
            String(", ").join(args),
            " is UB at i",
            w,
            ": it must not run",
        )
    return ends == Ends.poison()


def values(w: UInt32) -> List[Int128]:
    """The values that each test divides at `iW`: the boundary values, and
    at `i8` and wider, small values of both signs that leave remainders."""
    var vs = boundaries(w)
    if w >= 8:
        vs.extend([Int128(2), -2, 3, -3, 7, -7])
    return vs^


def runs_on_every_pair(
    exe_name: String, w: UInt32, vs: List[Int128]
) raises -> Tuple[Int, Int]:
    """Builds `@OP(%a: iW, %b: iW) -> iW` for each op and set of flags, as
    the executable `exe_name`, and runs each on every pair of `vs` whose
    result is not UB. Returns how many runs it skipped and how many gave
    poison."""
    var t = String("i", w)
    var funcs = List[String]()
    for s in spellings():
        var line = String("%r: ", t, " = ", s.text, " %a, %b")
        var params = String("%a: ", t, ", %b: ", t)
        funcs.append(func(s.name, params, t, [line, "ret %r"]))
    var exe = build(exe_name, module(funcs))
    var skipped = 0
    var poison = 0
    for a in vs:
        for b in vs:
            var args: List[String] = [spell(w, a), spell(w, b)]
            for s in spellings():
                var ends = divide(w, s.op, s.exact, a, b)
                if ends.kind == UB:
                    skipped += 1
                elif check(exe, w, s.name, args, ends):
                    poison += 1
    return (skipped, poison)


def test_each_op_and_flag_runs_at_every_width() raises:
    for w in one_register():
        var got = runs_on_every_pair(String("div-", w), w, values(w))
        assert_true(got[0] > 0, String("no UB skipped at i", w))
        assert_equal(
            got[1] > 0, w > 1, String("exact broken at i", w, ": ", got[1])
        )


def test_i8_divides_through_ax() raises:
    # `idivb` and `divb` divide `%ax` and leave the quotient in `%al` and
    # the remainder in `%ah`: quotients and remainders of every sign, and
    # those whose top bit is set.
    var vs: List[Int128] = [
        -128,
        -127,
        -100,
        -7,
        -2,
        -1,
        0,
        1,
        2,
        7,
        100,
        126,
        127,
    ]
    _ = runs_on_every_pair("div-ax", 8, vs)


def test_the_bits_above_the_width_do_not_change_the_result() raises:
    # The dividend is a sum and the divisor a difference of parameters,
    # which may leave a carry or a borrow above `N` bits: the op reads only
    # the low `N` bits. At `i1`, `true + true` is `false` with bit 1 set,
    # and `false - true` is `true` with every bit set.
    for w in one_register():
        var t = String("i", w)
        var funcs = List[String]()
        for s in spellings():
            var ops: List[String] = [
                String("%x: ", t, " = add %a, %b"),
                String("%y: ", t, " = sub %c, %d"),
                String("%r: ", t, " = ", s.text, " %x, %y"),
                "ret %r",
            ]
            var params = String(
                "%a: ", t, ", %b: ", t, ", %c: ", t, ", %d: ", t
            )
            funcs.append(func(s.name, params, t, ops))
        var exe = build(String("div-carry-", w), module(funcs))
        var sums: List[Tuple[Int128, Int128]]
        var differences: List[Tuple[Int128, Int128]]
        var bs = boundaries(w)
        if len(bs) == 5:
            var zero = bs[0]
            var one = bs[1]
            var minus = bs[2]
            var min = bs[3]
            var max = bs[4]
            sums = [
                (max, one),
                (min, minus),
                (minus, minus),
                (max, max),
                (min, min),
                (one, one),
            ]
            differences = [
                (min, one),
                (max, minus),
                (min, max),
                (zero, min),
                (one, max),
                (minus, one),
            ]
        else:
            sums = [
                (Int128(0), Int128(-1)),
                (Int128(-1), Int128(-1)),
                (Int128(-1), Int128(0)),
            ]
            differences = [(Int128(0), Int128(-1)), (Int128(-1), Int128(0))]
        for s in sums:
            for d in differences:
                var x = wrap(w, s[0] + s[1])
                var y = wrap(w, d[0] - d[1])
                var args: List[String] = [
                    spell(w, s[0]),
                    spell(w, s[1]),
                    spell(w, d[0]),
                    spell(w, d[1]),
                ]
                for sp in spellings():
                    var ends = divide(w, sp.op, sp.exact, x, y)
                    if ends.kind != UB:
                        _ = check(exe, w, sp.name, args, ends)


@fieldwise_init
struct Rule(Copyable, Movable):
    """One `#guard` of `lean/Koan/Core/Div.lean`: how `op`, with `exact`
    if set, ends on `a` and `b` at `iW`."""

    var w: UInt32
    var op: String
    var exact: Bool
    var a: Int128
    var b: Int128
    var ends: Ends


def test_the_model_agrees_with_lean() raises:
    # `#guard`s of `lean/Koan/Core/Div.lean` (#68), as signed values.
    var min64 = Int128(Int64.min)
    var max64 = Int128(Int64.max)
    var min33 = Int128(0) - (Int128(1) << 32)
    var max33 = (Int128(1) << 32) - 1
    var rules: List[Rule] = [
        Rule(8, "sdiv", False, -7, 2, Ends.of(-3)),
        Rule(8, "sdiv", False, 7, -2, Ends.of(-3)),
        Rule(8, "sdiv", False, 127, -1, Ends.of(-127)),
        Rule(8, "sdiv", False, -128, -128, Ends.of(1)),
        Rule(8, "sdiv", False, -128, -1, Ends.ub()),
        Rule(8, "sdiv", False, 5, 0, Ends.ub()),
        Rule(8, "sdiv", True, -6, 3, Ends.of(-2)),
        Rule(8, "sdiv", True, -7, -2, Ends.poison()),
        Rule(8, "sdiv", True, -128, 2, Ends.of(-64)),
        Rule(8, "sdiv", True, -128, -1, Ends.ub()),
        Rule(8, "udiv", False, -1, 2, Ends.of(127)),
        Rule(8, "udiv", False, -128, -1, Ends.of(0)),
        Rule(8, "udiv", False, 127, -128, Ends.of(0)),
        Rule(8, "udiv", True, -2, 2, Ends.of(127)),
        Rule(8, "udiv", True, -2, -1, Ends.poison()),
        Rule(8, "udiv", True, -1, -1, Ends.of(1)),
        Rule(8, "srem", False, -7, 2, Ends.of(-1)),
        Rule(8, "srem", False, 7, -2, Ends.of(1)),
        Rule(8, "srem", False, -128, 3, Ends.of(-2)),
        Rule(8, "srem", False, 127, -1, Ends.of(0)),
        Rule(8, "srem", False, -128, -1, Ends.ub()),
        Rule(8, "urem", False, -1, 2, Ends.of(1)),
        Rule(8, "urem", False, -128, -1, Ends.of(-128)),
        Rule(8, "urem", False, 127, -128, Ends.of(127)),
        Rule(8, "urem", False, 5, 0, Ends.ub()),
        # At `i1`, `true` is -1, the signed minimum and all ones.
        Rule(1, "sdiv", False, -1, -1, Ends.ub()),
        Rule(1, "sdiv", True, -1, -1, Ends.ub()),
        Rule(1, "sdiv", False, 0, -1, Ends.of(0)),
        Rule(1, "sdiv", True, 0, -1, Ends.of(0)),
        Rule(1, "sdiv", False, -1, 0, Ends.ub()),
        Rule(1, "srem", False, -1, -1, Ends.ub()),
        Rule(1, "srem", False, 0, -1, Ends.of(0)),
        Rule(1, "udiv", False, -1, -1, Ends.of(-1)),
        Rule(1, "udiv", True, 0, -1, Ends.of(0)),
        Rule(1, "udiv", False, -1, 0, Ends.ub()),
        Rule(1, "urem", False, -1, -1, Ends.of(0)),
        Rule(7, "sdiv", False, -64, -1, Ends.ub()),
        Rule(7, "sdiv", True, 63, 2, Ends.poison()),
        Rule(7, "udiv", True, -2, 63, Ends.of(2)),
        Rule(7, "srem", False, -64, 63, Ends.of(-1)),
        Rule(7, "urem", False, -64, 63, Ends.of(1)),
        Rule(33, "sdiv", False, max33, -1, Ends.of(min33 + 1)),
        Rule(33, "udiv", False, min33, 2, Ends.of(Int128(1) << 31)),
        Rule(33, "srem", False, min33, max33, Ends.of(-1)),
        Rule(33, "urem", False, -1, min33, Ends.of(max33)),
        Rule(64, "sdiv", False, min64, -1, Ends.ub()),
        Rule(64, "sdiv", False, -1, min64, Ends.of(0)),
        Rule(64, "sdiv", True, min64, max64, Ends.poison()),
        Rule(64, "udiv", False, -1, min64, Ends.of(1)),
        Rule(64, "udiv", True, min64, min64, Ends.of(1)),
        Rule(64, "srem", False, min64, max64, Ends.of(-1)),
        Rule(64, "urem", False, min64, max64, Ends.of(1)),
    ]
    for g in rules:
        var got = divide(g.w, g.op, g.exact, g.a, g.b)
        assert_true(
            got == g.ends,
            String(
                got,
                " != ",
                g.ends,
                ": ",
                g.op,
                " exact=",
                g.exact,
                " ",
                g.a,
                " ",
                g.b,
                " at i",
                g.w,
            ),
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
