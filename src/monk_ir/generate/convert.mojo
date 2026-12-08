"""Conversions between floats and integers in generated programs (#47,
pmatos/funk#241).

`@convert.to_int` takes an `f32` or `f64` and returns `fptosi` and `fptoui`
of it, each at a random width of the backend, and its bits by `bitcast`.
`@convert.from_int` takes an integer of a random width of the backend and
returns `sitofp` and `uitofp` of it, each to `f32` or `f64`.

Their arguments are often special floats and boundary integers, and the
float arguments are often quarters near the ends of a width's range, so
that both a truncation and the range check show in the results. One run of
`@convert.to_int` has the results that the generator computes from the
value it built: the integer truncated toward zero, or `poison` where the
width does not hold it. When `fptoui` converts to `i128`, whose unsigned
range ends at `2^128 - 1`, two more stated runs pin the largest float below
`2^128` and a float at or above it, negative or NaN, which are `poison`
apart from the first. The other runs are compared with native code. None
of these ops makes a choice: a conversion's result is one value or poison,
and `bitcast` reads the argument's own bits.
"""

from monk_ir.dialects.core.float_text import spell_float
from monk_ir.dialects.core.types import float_type, int_type
from monk_ir.generate.draw import backend_widths, pick
from monk_ir.generate.floats import formats, literal, rounding
from monk_ir.generate.program import FUEL, Expect, Run, argument
from monk_ir.generate.rng import Rng
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol

comptime TO_INT = "convert.to_int"
comptime FROM_INT = "convert.from_int"


@fieldwise_init
struct Quarter(Copyable, Movable):
    """A float that is a whole number of quarters: `-q / 2^scale` when
    `negative`, and `q / 2^scale` otherwise, where `scale` is 2, or 0 for a
    number whose quarters `UInt128` cannot count."""

    var negative: Bool
    var q: UInt128
    var scale: Int

    def whole(self) -> UInt128:
        """The number truncated toward zero, without its sign."""
        return self.q >> UInt128(self.scale)


def top_bit(q: UInt128) -> Int:
    """The index of the highest set bit of `q`, which is not 0."""
    var h = 0
    var v = q
    while v > 1:
        v >>= 1
        h += 1
    return h


def exact(var x: Quarter, m: UInt32) -> Quarter:
    """`x` with the bits of `q` dropped that `m` bits of mantissa cannot
    hold, so the float holds it exactly."""
    if x.q != 0:
        var h = top_bit(x.q)
        if h > Int(m):
            var drop = UInt128(h - Int(m))
            x.q = (x.q >> drop) << drop
    return x^


def bits_of(x: Quarter, e: UInt32, m: UInt32) -> UInt128:
    """The bits of `x` at `float<e,m>`, which holds it exactly and does not
    overflow."""
    var sign = (UInt128(1) << UInt128(e + m)) if x.negative else 0
    if x.q == 0:
        return sign
    var h = top_bit(x.q)
    var biased = UInt128(h - x.scale + (1 << Int(e - 1)) - 1)
    var mantissa: UInt128
    if h <= Int(m):
        mantissa = x.q << UInt128(Int(m) - h)
    else:
        mantissa = x.q >> UInt128(h - Int(m))
    mantissa &= (UInt128(1) << UInt128(m)) - 1
    return sign | (biased << UInt128(m)) | mantissa


def quarter(mut rng: Rng, w: UInt32) -> Quarter:
    """A number of quarters near an end of `iW`'s range, or small."""
    var negative = rng.one_in(2)
    var whole: UInt128
    var k = rng.below(4)
    if k == 0:
        whole = UInt128(rng.below(8))
    elif k == 1:
        whole = UInt128(1) << UInt128(w - 1)
    elif k == 2 and w < 128:
        whole = UInt128(1) << UInt128(w)
    else:
        whole = (UInt128(1) << UInt128(w - 1)) - 1
    if whole > 2 and rng.one_in(2):
        whole -= UInt128(rng.below(3))
    var fraction = UInt128(rng.below(4))
    if whole >> 126 != 0:
        return Quarter(negative, whole, 0)
    return Quarter(negative, (whole << 2) | fraction, 2)


def signed_text(w: UInt32, negative: Bool, magnitude: UInt128) -> String:
    """The integer `-magnitude` or `magnitude`, which `iW` holds, as
    `koan-ref` prints it."""
    if w == 1:
        return "true" if magnitude != 0 else "false"
    if negative and magnitude != 0:
        return String("-", magnitude)
    return String(magnitude)


def fptosi(w: UInt32, x: Quarter) -> String:
    """`fptosi` of `x` to `iW`."""
    var whole = x.whole()
    var half = UInt128(1) << UInt128(w - 1)
    if (x.negative and whole > half) or (not x.negative and whole >= half):
        return "poison"
    return signed_text(w, x.negative, whole)


def fptoui(w: UInt32, x: Quarter) -> String:
    """`fptoui` of `x` to `iW`."""
    var whole = x.whole()
    if whole == 0:
        return signed_text(w, False, 0)
    if x.negative or (w < 128 and whole >= UInt128(1) << UInt128(w)):
        return "poison"
    if whole >= UInt128(1) << UInt128(w - 1):
        if w == 1:
            return "true"
        return String(
            "-", ~whole + 1 if w == 128 else (UInt128(1) << UInt128(w)) - whole
        )
    return signed_text(w, False, whole)


def bits_text(k: UInt32, b: UInt128) -> String:
    """The bits `b` read as `iK`, signed."""
    if b >= UInt128(1) << UInt128(k - 1):
        return String("-", (UInt128(1) << UInt128(k)) - b)
    return String(b)


def at_128(e: UInt32, m: UInt32) -> UInt128:
    """The bits of `2^128` at `float<e,m>`, which is an infinity at a format
    whose exponent is too small to hold it."""
    return UInt128((1 << Int(e - 1)) - 1 + 128) << UInt128(m)


def edge_below(e: UInt32, m: UInt32) -> Tuple[UInt128, String]:
    """The bits of the largest float of `float<e,m>` below `2^128`, and what
    `fptoui` to `i128` gives of it.

    The largest float below `2^128` is `2^128` less `2^(127-m)`, which
    `fptoui` truncates toward zero. That is within `i128`'s unsigned range,
    `0` to `2^128 - 1`, so the conversion gives the number, and the bit
    pattern `i128` stores has its sign bit set: read as signed it is the
    negative `-2^(127-m)`. At `f32`, whose `2^128` is an infinity, the
    largest finite value is that float. `fptosi` gives poison of it at every
    width, since `2^127 - 1` is smaller.
    """
    var inf = ((UInt128(1) << UInt128(e)) - 1) << UInt128(m)
    var at = at_128(e, m)
    return (
        at - 1 if at < inf else inf - 1,
        String("-", UInt128(1) << UInt128(127 - m)),
    )


def edge_poison(mut rng: Rng, e: UInt32, m: UInt32) -> UInt128:
    """The bits of a float of `float<e,m>` that `fptoui` to `i128` gives
    poison on: `2^128` or the float above it, either of them negative, a
    negative that large, an infinity, or a NaN."""
    var one = UInt128(1)
    var sign = one << UInt128(e + m)
    var inf = ((one << UInt128(e)) - 1) << UInt128(m)
    var at = at_128(e, m)
    var quiet = one << UInt128(m - 1)
    var nan = inf | quiet | (UInt128(rng.next_u64()) & (quiet - 1))
    var values = List[UInt128]()
    if at < inf:
        values.append(at)
        values.append(at + 1)
        values.append(sign | (at - 1))
        values.append(sign | at)
    else:
        values.append(sign | (inf - 1))
        values.append(sign | inf)
    values.append(inf)
    values.append(nan)
    values.append(sign | nan)
    return values[pick(rng, len(values))]


def to_int(mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef):
    """Add `@convert.to_int` and its runs."""
    var fs = formats()
    var fmt = fs[pick(rng, len(fs))]
    var e = fmt[0]
    var m = fmt[1]
    var k = 1 + e + m
    var ws = backend_widths()
    var signed = ws[pick(rng, len(ws))]
    var unsigned = ws[pick(rng, len(ws))]
    var entry = Block("entry")
    entry.ops.append(
        Op("fptosi", loc).operand("a").result("s", int_type(signed))
    )
    entry.ops.append(
        Op("fptoui", loc).operand("a").result("u", int_type(unsigned))
    )
    entry.ops.append(Op("bitcast", loc).operand("a").result("b", int_type(k)))
    entry.ops.append(Op("ret", loc).operand("s").operand("u").operand("b"))
    module = module^.func(
        Func(TO_INT)
        .param("a", float_type(e, m))
        .result(int_type(signed))
        .result(int_type(unsigned))
        .result(int_type(k))
        .block(entry^)
    )

    var symbol = print_symbol(String(TO_INT))
    var near = signed if rng.one_in(2) else unsigned
    var x = exact(quarter(rng, near), m)
    var bits = bits_of(x, e, m)
    var expected: List[String] = [
        fptosi(signed, x),
        fptoui(unsigned, x),
        bits_text(k, bits),
    ]
    var stated = spell_float(e, m, bits)
    runs.append(
        Run(
            symbol,
            [stated],
            FUEL,
            Expect.values(expected^),
            False,
        )
    )
    # `fptoui` to `i128` has the widest unsigned range, and `quarter` cannot
    # build a number at or above `2^128` in a `UInt128`, so pin both sides of
    # that edge with stated results: the largest float below it, and a float
    # at or above it, negative or NaN, which the spec makes poison. Their
    # arguments are kept out of the runs below, which would else repeat one.
    var reserved = List[String]()
    if unsigned == 128:
        var edge = edge_below(e, m)
        var edge_text = spell_float(e, m, edge[0])
        var below: List[String] = [
            "poison",
            edge[1],
            bits_text(k, edge[0]),
        ]
        reserved.append(edge_text.copy())
        runs.append(
            Run(
                symbol,
                [edge_text],
                FUEL,
                Expect.values(below^),
                False,
            )
        )
        var fail = edge_poison(rng, e, m)
        var fail_text = spell_float(e, m, fail)
        var out: List[String] = ["poison", "poison", bits_text(k, fail)]
        reserved.append(fail_text.copy())
        runs.append(
            Run(
                symbol,
                [fail_text],
                FUEL,
                Expect.values(out^),
                False,
            )
        )
    # A small number and three quarters, which both widths hold once
    # truncated, so that rounding in place of truncation shows.
    var limit = 1 if signed == 1 or unsigned == 1 else 8
    var small = Quarter(False, (UInt128(rng.below(UInt64(limit))) << 2) | 3, 2)
    var seen: List[String] = [stated^]
    var three_quarters = spell_float(e, m, bits_of(small, e, m))
    if three_quarters not in seen and three_quarters not in reserved:
        seen.append(three_quarters^)
    for _ in range(3):
        var a: String
        if rng.one_in(2):
            a = literal(rng, e, m)
        else:
            var y = exact(quarter(rng, near), m)
            a = spell_float(e, m, bits_of(y, e, m))
        if a not in seen and a not in reserved:
            seen.append(a)
    for i in range(1, len(seen)):
        runs.append(Run(symbol, [seen[i]], FUEL, None, False))


def from_int(
    mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef
):
    """Add `@convert.from_int` and its runs."""
    var ws = backend_widths()
    var w = ws[pick(rng, len(ws))]
    var fs = formats()
    var to_s = fs[pick(rng, len(fs))]
    var to_u = fs[pick(rng, len(fs))]
    var ts = float_type(to_s[0], to_s[1])
    var tu = float_type(to_u[0], to_u[1])
    var entry = Block("entry")
    entry.ops.append(
        Op("sitofp", loc).attr(rounding()).operand("n").result("s", ts.copy())
    )
    entry.ops.append(
        Op("uitofp", loc).attr(rounding()).operand("n").result("u", tu.copy())
    )
    entry.ops.append(Op("ret", loc).operand("s").operand("u"))
    module = module^.func(
        Func(FROM_INT)
        .param("n", int_type(w))
        .result(ts^)
        .result(tu^)
        .block(entry^)
    )
    var symbol = print_symbol(String(FROM_INT))
    var seen = List[String]()
    for _ in range(3):
        var n = argument(rng, w)
        if n not in seen:
            seen.append(n)
    for n in seen:
        runs.append(Run(symbol, [n], FUEL, None, False))


def add(mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef):
    """Add both conversion functions and their runs."""
    to_int(rng, module, runs, loc)
    from_int(rng, module, runs, loc)
