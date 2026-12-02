"""Ops of a generated function that stay defined on defined operands: the
methods that funk's `bounded.rs` adds to the generator's `Body` to make
them (pmatos/funk#165).
"""

from monk_ir.dialects.core.compare import predicates
from monk_ir.dialects.core.div import division_ops
from monk_ir.dialects.core.bitwise import shift_ops
from monk_ir.dialects.core.types import int_type, int_width
from monk_ir.generate.body import Body
from monk_ir.generate.draw import constant, pick
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Op


def const_int(mut rng: Rng, mut body: Body, v: Int128, t: Type) -> String:
    """A constant of a small value, spelled for `t`: 0 or 1 at `i1`
    (funk's `Body::int`)."""
    var w = int_width(t)
    var bit = Bool(w) and w.value() == 1
    var a: Attr
    if bit and v == 0:
        a = Attr.word("false")
    elif bit:
        a = Attr.word("true")
    else:
        a = Attr.int(v)
    var op = Op("const", body.loc(rng)).attr(a^)
    return body.result_of(rng, op^, t)


def binary(
    mut rng: Rng,
    mut body: Body,
    name: String,
    a: String,
    b: String,
    t: Type,
) -> String:
    """The op `name` of `a` and `b`, of type `t`."""
    var op = Op(name, body.loc(rng)).operand(a).operand(b)
    return body.result_of(rng, op^, t)


def compare(
    mut rng: Rng, mut body: Body, predicate: String, a: String, b: String
) -> String:
    """`icmp` of `a` and `b` by `predicate`."""
    var op = (
        Op("icmp", body.loc(rng))
        .attr(Attr.word(predicate))
        .operand(a)
        .operand(b)
    )
    return body.result_of(rng, op^, int_type(1))


def operand(mut rng: Rng, mut body: Body, t: Type) -> String:
    """A recent value of type `t`, or sometimes a new constant."""
    var have = body.of_type(t)
    if len(have) == 0 or rng.one_in(6):
        var w = int_width(t).value()
        var loc = body.loc(rng)
        var op = Op("const", loc).attr(constant(rng, w))
        return body.result_of(rng, op^, t)
    var start = len(have) - 4 if len(have) > 4 else 0
    return have[start + pick(rng, len(have) - start)]


def defined(mut rng: Rng, mut body: Body, t: Type) -> String:
    """A new value of type `t` from recent values, by an op that gives no
    poison on defined operands: no flags, a shift amount below the width,
    and a divisor from 1 to 7."""
    var w = int_width(t).value()
    var a = operand(rng, body, t)
    var b = operand(rng, body, t)
    var k = Int(rng.below(UInt64(8) if w == 1 else UInt64(14)))
    if k <= 5:
        var names: List[String] = ["add", "sub", "mul", "and", "or", "xor"]
        return binary(rng, body, names[k], a, b, t)
    if k == 6 or k == 7:
        var preds = predicates()
        var p = preds[pick(rng, len(preds))]
        var c = compare(rng, body, p, a, b)
        var op = Op("select", body.loc(rng)).operand(c).operand(a).operand(b)
        return body.result_of(rng, op^, t)
    if k == 8 or k == 9:
        var top = const_int(rng, body, Int128(w - 1), t)
        var amount = binary(rng, body, "and", b, top, t)
        var shifts = shift_ops()
        var s = shifts[pick(rng, len(shifts))]
        return binary(rng, body, s, a, amount, t)
    if k == 10:
        var seven = const_int(rng, body, 7, t)
        var low = binary(rng, body, "and", b, seven, t)
        var one = const_int(rng, body, 1, t)
        var divisor = binary(rng, body, "or", low, one, t)
        var divs = division_ops()
        var d = divs[pick(rng, len(divs))][0]
        return binary(rng, body, d, a, divisor, t)
    if k == 13:
        var op = Op("freeze", body.loc(rng)).operand(a)
        return body.result_of(rng, op^, t)
    var casts = body.casts_to(t)
    if len(casts) == 0:
        return binary(rng, body, "xor", a, b, t)
    var c = casts[pick(rng, len(casts))]
    var op = Op(c[0], body.loc(rng)).operand(c[1])
    return body.result_of(rng, op^, t)
