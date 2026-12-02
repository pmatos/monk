"""Float functions of a generated program (pmatos/funk#219): the port of funk's
`generate/floats.rs`.

Each function computes at `f32` or `f64`, the formats that the backend
lowers, on arguments that are often a zero, an infinity, a quiet or a
signalling NaN with a payload, or a boundary value. Its body is one block: a
chain of float ops, each of which takes the value before it as its first
operand, so every op's result reaches `ret`. The ops are the arithmetic ops
and `fpext` and `fptrunc` between the two formats, whose other operands are
parameters, earlier values or float constants. Each may make a NaN choice
(ADR-2026-11-09-1549), which the harness judges on the NaNs that `koan-ref`
tries (ADR-2026-11-16-1630). A function may also return `fcmp` of the
chain's last value and another.

A run never computes on a NaN's bits with an integer op, has no fast-math
flag and no UB, and makes no choice but NaN choices: its results are float
values and `fcmp` results.

Each NaN choice costs no bit on the harness's first run of `koan-ref`, and
`bitsFor(1 + k)` bits on its second, which tries the `k` NaNs that native
code returned. A function has at most `MAX_FLOAT_RESULTS` float results, so
`k <= 2` and a choice costs at most 2 bits, and at most `MAX_NAN_OPS` ops
that may choose a NaN, so a path charges at most 10 bits: the budget of a
generated run (`CHOICE_BITS` in `scripts/harness/programs.py`).
"""

from monk_ir.dialects.core.compare import float_predicates
from monk_ir.dialects.core.float_arith import float_arith_table
from monk_ir.dialects.core.float_text import spell_float
from monk_ir.dialects.core.types import float_format, float_type, int_type
from monk_ir.generate.draw import pick
from monk_ir.generate.program import FUEL, Run
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Def, Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func
from monk_ir.text.chars import print_symbol

comptime MAX_NAN_OPS: Int = 5
"""The most ops of a float function that may make a NaN choice."""

comptime MAX_FLOAT_RESULTS: Int = 2
"""The most float results of a float function."""

comptime FLOAT_PREFIX = "float."
"""The start of the name of a float function."""


def formats() -> List[Tuple[UInt32, UInt32]]:
    """The formats that the backend lowers, as `(e, m)`."""
    return [(UInt32(8), UInt32(23)), (UInt32(11), UInt32(52))]


def rounding() -> Attr:
    """The rounding mode of a float op: `round(rne)` (funk's `round`)."""
    return Attr.app("round", [Attr.word("rne")])


def special_bits(mut rng: Rng, e: UInt32, m: UInt32) -> UInt128:
    """Bits of `float<e,m>`, often a special value: a zero, one, an
    infinity, a quiet or signalling NaN, either with a payload, the smallest
    subnormal, the smallest normal or the largest finite value, each of
    either sign."""
    var width = UInt128(1 + e + m)
    var one = UInt128(1)
    var sign: UInt128 = 0
    if rng.one_in(2):
        sign = one << UInt128(e + m)
    var exp_ones = ((one << UInt128(e)) - 1) << UInt128(m)
    var quiet = one << UInt128(m - 1)
    var payload = UInt128(rng.next_u64()) & (quiet - 1)
    var k = rng.below(12)
    var magnitude: UInt128
    if k == 0:
        magnitude = 0
    elif k == 1:
        magnitude = ((one << UInt128(e - 1)) - 1) << UInt128(m)
    elif k == 2:
        magnitude = exp_ones
    elif k == 3:
        magnitude = exp_ones | quiet
    elif k == 4:
        magnitude = exp_ones | quiet | payload
    elif k == 5:
        magnitude = exp_ones | (payload if payload > 1 else one)
    elif k == 6:
        magnitude = 1
    elif k == 7:
        magnitude = one << UInt128(m)
    elif k == 8:
        magnitude = exp_ones - 1
    else:
        var hi = UInt128(rng.next_u64())
        var lo = UInt128(rng.next_u64())
        var bits = (hi << 64) | lo
        return bits & ((one << width) - 1)
    return sign | magnitude


def literal(mut rng: Rng, e: UInt32, m: UInt32) -> String:
    """A float literal of `float<e,m>` from `special_bits`."""
    return spell_float(e, m, special_bits(rng, e, m))


struct Chain(Movable):
    """The ops of a float function so far, and its values in scope."""

    var loc: LocRef
    """The location of every op."""
    var ops: List[Op]
    """The ops so far."""
    var values: List[Def]
    """The values in scope."""
    var next: Int
    """The number of the last value."""

    def __init__(out self, loc: LocRef):
        """A chain of no ops at `loc`."""
        self.loc = loc
        self.ops = List[Op]()
        self.values = List[Def]()
        self.next = 0

    def push(mut self, var op: Op, t: Type) -> String:
        """Adds `op` with a new result of type `t`, and returns the
        result."""
        self.next += 1
        var n = String("v", self.next)
        self.ops.append(op^.result(n, t.copy()))
        self.values.append(Def(n, t.copy()))
        return n^

    def operand(mut self, mut rng: Rng, t: Type) -> String:
        """A value of type `t`: one in scope, or a new constant."""
        var same = List[String]()
        for v in self.values:
            if v.ty == t:
                same.append(v.name)
        if len(same) > 0 and not rng.one_in(3):
            return same[pick(rng, len(same))]
        var fmt = float_format(t).value()
        var c = Op("const", self.loc).attr(
            Attr.float(literal(rng, fmt[0], fmt[1]))
        )
        return self.push(c^, t)

    def compare(mut self, mut rng: Rng, last: String, t: Type) -> String:
        """`fcmp` of `last` and another value of its type."""
        var other = self.operand(rng, t)
        var preds = float_predicates()
        var p = preds[pick(rng, len(preds))]
        var op = (
            Op("fcmp", self.loc).attr(Attr.word(p)).operand(last).operand(other)
        )
        return self.push(op^, int_type(1))

    def step(mut self, mut rng: Rng, last: String, t: Type) -> Def:
        """One op that takes `last` of type `t` first, as its result and the
        result's type."""
        var fmt = float_format(t).value()
        var fs = formats()
        if rng.one_in(6):
            var op: Op
            var to: Tuple[UInt32, UInt32]
            if fmt[0] == fs[0][0] and fmt[1] == fs[0][1]:
                op = Op("fpext", self.loc)
                to = fs[1]
            else:
                op = Op("fptrunc", self.loc).attr(rounding())
                to = fs[0]
            var u = float_type(to[0], to[1])
            var r = self.push(op^.operand(last), u)
            return Def(r^, u^)
        var table = float_arith_table()
        var entry = table[pick(rng, len(table))]
        var op = Op(entry[0], self.loc)
        if entry[2]:
            op = op^.attr(rounding())
        op = op^.operand(last)
        for _ in range(1, entry[1]):
            var x = self.operand(rng, t)
            op = op^.operand(x)
        var r = self.push(op^, t)
        return Def(r^, t.copy())


def function(
    mut rng: Rng, var name: String, loc: LocRef, mut runs: List[Run]
) -> Func:
    """The float function `name`, with its runs added to `runs`: one to
    three parameters of one format, a chain of one to `MAX_NAN_OPS` ops,
    and as results the chain's last value, and maybe an earlier float and an
    `fcmp` result."""
    var fs = formats()
    var fmt = fs[pick(rng, len(fs))]
    var e = fmt[0]
    var m = fmt[1]
    var t = float_type(e, m)
    var f = Func(name^)
    var chain = Chain(loc)
    for k in range(Int(1 + rng.below(3))):
        var p = String("p", k)
        chain.values.append(Def(p, t.copy()))
        f = f^.param(p, t.copy())
    var last = chain.values[pick(rng, len(chain.values))].name
    var ty = t.copy()
    var floats = List[Def]()
    for _ in range(Int(1 + rng.below(UInt64(MAX_NAN_OPS)))):
        var d = chain.step(rng, last, ty)
        last = d.name
        ty = d.ty.copy()
        floats.append(d^)
    var results: List[Def] = [Def(last, ty.copy())]
    var earlier = len(floats) - 1
    for _ in range(1, MAX_FLOAT_RESULTS):
        if earlier > 0 and rng.one_in(3):
            results.append(floats[pick(rng, earlier)].copy())
    if rng.one_in(3):
        var c = chain.compare(rng, last, ty)
        results.append(Def(c^, int_type(1)))
    var ret = Op("ret", loc)
    for r in results:
        ret = ret^.operand(r.name)
        f = f^.result(r.ty.copy())
    var entry = Block("entry")
    for op in chain.ops:
        entry = entry^.op(op.copy())
    f = f^.block(entry^.op(ret^))
    runs.extend(runs_of(rng, f, e, m))
    return f^


def runs_of(mut rng: Rng, f: Func, e: UInt32, m: UInt32) -> List[Run]:
    """One to four distinct argument vectors for the float function `f`,
    whose parameters are of `float<e,m>` (funk's `runs`)."""
    var seen = List[List[String]]()
    for _ in range(Int(1 + rng.below(4))):
        var args = List[String]()
        for _ in range(len(f.params)):
            args.append(literal(rng, e, m))
        if args not in seen:
            seen.append(args^)
    var out = List[Run]()
    for args in seen:
        out.append(Run(print_symbol(f.name), args.copy(), FUEL, None, False))
    return out^
