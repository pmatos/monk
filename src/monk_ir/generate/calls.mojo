"""Calls between the functions of a generated module (`call`, pmatos/funk#20): the
port of funk's `generate/calls.rs`.

Every function's symbol and type are chosen before any body, so a call may
name any function of the module: one before its caller, one after it, or the
caller itself, which makes direct and mutual recursion. A call passes a value
of the right type for each of its callee's parameters, values in scope or new
ones, and defines one new value for each of its callee's results: none, one
or several.
"""

from monk_ir.dialects.core.types import int_type
from monk_ir.generate.body import Body, Callee
from monk_ir.generate.define import value
from monk_ir.generate.draw import Widths, pick, width
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Def, Op
from monk_ir.ir.module import FuncType


def types(mut rng: Rng, widths: Widths) -> List[Type]:
    """Zero to three integer types of `widths`."""
    var out = List[Type]()
    for _ in range(Int(rng.below(4))):
        out.append(int_type(width(rng, widths)))
    return out^


def signature(mut rng: Rng, var name: String, widths: Widths) -> Callee:
    """The function `name`, with zero to three parameters and zero to three
    results, of any widths."""
    var params = types(rng, widths)
    var results = types(rng, widths)
    return Callee(name^, FuncType(params^, results^))


def call(mut rng: Rng, mut body: Body):
    """Adds a `call` of a function of the module to the block, and its
    results to the values in scope."""
    var callee = body.funcs[pick(rng, len(body.funcs))].copy()
    var args = List[String]()
    for t in callee.ty.params:
        args.append(value(rng, body, t))
    var op = Op("call", body.loc(rng)).attr(Attr.sym(callee.name))
    for a in args:
        op = op^.operand(a)
    for t in callee.ty.results:
        var n = body.fresh_name(rng)
        op = op^.result(n, t.copy())
        body.values.append(Def(n, t.copy()))
    body.ops.append(op^)
