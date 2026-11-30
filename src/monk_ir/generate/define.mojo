"""New values of a generated function: `define`, funk's `Body::define` of
`generate.rs`, and `value`, of `blocks.rs`.
"""

from monk_ir.dialects.core.arith import wrap_flag_sets
from monk_ir.dialects.core.bitwise import bitwise_ops, shift_ops
from monk_ir.dialects.core.compare import predicates
from monk_ir.dialects.core.div import division_ops
from monk_ir.dialects.core.types import int_type, int_width
from monk_ir.generate.body import Body
from monk_ir.generate.defined import defined
from monk_ir.generate.draw import constant, pick
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Op


def define(mut rng: Rng, mut body: Body, t: Type) -> String:
    """Defines a new value of type `t` and returns its name: a width change
    of an earlier value of another width, `icmp` of two earlier values of
    one type when `t` is `i1`, `select` on an earlier `i1` of two earlier
    values of type `t`, `add`, `sub` or `mul` of two, with any of their
    flags, a bitwise op or a shift of two, a division or remainder of two,
    `freeze` of one, `poison`, or a constant."""
    if body.safe:
        return defined(rng, body, t)
    var same = body.of_type(t)
    var casts = body.casts_to(t)
    var i1 = int_type(1)
    var conds = body.of_type(i1)
    var loc = body.loc(rng)
    var op: Op
    if len(casts) > 0 and rng.one_in(3):
        var c = casts[pick(rng, len(casts))]
        op = Op(c[0], loc).operand(c[1])
    elif t == i1 and len(body.values) > 0 and rng.one_in(3):
        var v = body.values[pick(rng, len(body.values))].copy()
        var others = body.of_type(v.ty)
        var b = others[pick(rng, len(others))]
        var preds = predicates()
        var p = preds[pick(rng, len(preds))]
        op = Op("icmp", loc).attr(Attr.word(p)).operand(v.name).operand(b)
    elif len(conds) > 0 and len(same) > 0 and rng.one_in(4):
        var c = conds[pick(rng, len(conds))]
        var x = same[pick(rng, len(same))]
        var y = same[pick(rng, len(same))]
        op = Op("select", loc).operand(c).operand(x).operand(y)
    elif len(same) > 0 and rng.one_in(5):
        var divs = division_ops()
        var d = divs[pick(rng, len(divs))]
        op = Op(d[0], loc)
        if d[1] and rng.one_in(2):
            op = op^.attr(Attr.word("exact"))
        var x = same[pick(rng, len(same))]
        var y = same[pick(rng, len(same))]
        op = op^.operand(x).operand(y)
    elif len(same) > 0 and rng.one_in(2):
        var k = Int(rng.below(10))
        if k == 0:
            op = Op("freeze", loc).operand(same[pick(rng, len(same))])
        elif k >= 4:
            var names = bitwise_ops()
            names.extend(shift_ops())
            var x = same[pick(rng, len(same))]
            var y = same[pick(rng, len(same))]
            op = Op(names[k - 4], loc).operand(x).operand(y)
        else:
            var names: List[String] = ["add", "sub", "mul"]
            var sets = wrap_flag_sets()
            var flags = sets[pick(rng, len(sets))].copy()
            op = Op(names[k - 1], loc)
            for f in flags:
                op = op^.attr(Attr.word(f))
            var x = same[pick(rng, len(same))]
            var y = same[pick(rng, len(same))]
            op = op^.operand(x).operand(y)
    elif rng.one_in(8):
        op = Op("poison", loc)
    else:
        var w = int_width(t).value()
        op = Op("const", loc).attr(constant(rng, w))
    return body.result_of(rng, op^, t)


def value(mut rng: Rng, mut body: Body, t: Type) -> String:
    """A value of type `t` in scope: often one that is, otherwise a new
    one."""
    var have = body.of_type(t)
    if len(have) > 0 and not rng.one_in(4):
        return have[pick(rng, len(have))]
    return define(rng, body, t)
