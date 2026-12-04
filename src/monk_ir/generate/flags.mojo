"""Fast-math flags in generated programs (#47, pmatos/funk#242).

`@flags.op` applies one float op of arithmetic to its `f32` or `f64`
parameters and compares the first two with `fcmp`. The op carries `nnan`,
`ninf` or both, and maybe `nsz`, and `fcmp` carries the same `nnan` and
`ninf`. One run passes a NaN or an infinity that a flag forbids as the first
argument, so both results must be poison. The other runs, often on zeros,
infinities and NaNs, are compared with native code, whose any value refines
poison. `nsz` makes the sign of a zero result a choice, and the op may make
a NaN choice: at most 3 bits of a generated run's 10.
"""

from monk_ir.dialects.core.compare import float_predicates
from monk_ir.dialects.core.float_arith import float_arith_table
from monk_ir.dialects.core.float_text import spell_float
from monk_ir.dialects.core.types import float_type, int_type
from monk_ir.generate.draw import pick
from monk_ir.generate.floats import formats, literal, rounding
from monk_ir.generate.program import FUEL, Expect, Run
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol

comptime FUNCTION = "flags.op"


def forbidden(
    mut rng: Rng, e: UInt32, m: UInt32, nnan: Bool, ninf: Bool
) -> String:
    """A NaN when `nnan` holds and an infinity when `ninf` holds, either
    sign, spelled at `float<e,m>`."""
    var sign = (UInt128(1) << UInt128(e + m)) if rng.one_in(2) else 0
    var inf = ((UInt128(1) << UInt128(e)) - 1) << UInt128(m)
    var nan = inf | (UInt128(1) << UInt128(m - 1))
    if nnan and (not ninf or rng.one_in(2)):
        return spell_float(e, m, sign | nan)
    return spell_float(e, m, sign | inf)


def add(mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef):
    """Add `@flags.op` and its runs."""
    var fs = formats()
    var fmt = fs[pick(rng, len(fs))]
    var e = fmt[0]
    var m = fmt[1]
    var t = float_type(e, m)
    var table = float_arith_table()
    var entry = table[pick(rng, len(table))]
    var params = max(entry[1], 2)
    var k = rng.below(3)
    var nnan = k != 1
    var ninf = k != 0
    var nsz = rng.one_in(2)

    var op = Op(entry[0], loc)
    var cmp = Op("fcmp", loc)
    if nnan:
        op = op^.attr(Attr.word("nnan"))
        cmp = cmp^.attr(Attr.word("nnan"))
    if ninf:
        op = op^.attr(Attr.word("ninf"))
        cmp = cmp^.attr(Attr.word("ninf"))
    if nsz:
        op = op^.attr(Attr.word("nsz"))
    if entry[2]:
        op = op^.attr(rounding())
    for i in range(entry[1]):
        op = op^.operand(String("p", i))
    var preds = float_predicates()
    cmp = cmp^.attr(Attr.word(preds[pick(rng, len(preds))]))
    var f = Func(FUNCTION)
    for i in range(params):
        f = f^.param(String("p", i), t.copy())
    var body = Block("entry")
    body.ops.append(op^.result("r", t.copy()))
    body.ops.append(cmp^.operand("p0").operand("p1").result("c", int_type(1)))
    body.ops.append(Op("ret", loc).operand("r").operand("c"))
    module = module^.func(f^.result(t^).result(int_type(1)).block(body^))

    var symbol = print_symbol(String(FUNCTION))
    var stated: List[String] = [forbidden(rng, e, m, nnan, ninf)]
    for _ in range(1, params):
        stated.append(literal(rng, e, m))
    var poison: List[String] = ["poison", "poison"]
    var seen: List[List[String]] = [stated.copy()]
    runs.append(Run(symbol, stated^, FUEL, Expect.values(poison^), False))
    for _ in range(3):
        var args = List[String]()
        for _ in range(params):
            args.append(literal(rng, e, m))
        if args not in seen:
            seen.append(args.copy())
            runs.append(Run(symbol, args^, FUEL, None, False))
