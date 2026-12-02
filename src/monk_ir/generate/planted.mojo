"""Functions of a generated program planted to end one way (pmatos/funk#165): the port
of funk's `generate/planted.rs`.

The generator says how these runs must end, so it is a second opinion on
`koan-ref`'s report. Each kind of UB comes with a near miss, one operand
away from it, whose result is known:

| UB | near miss |
| --- | --- |
| `cond_br` on poison | `cond_br` on a constant |
| `unreachable` reached | the branch past it taken |
| a division by zero | a division by 1 |
| a division by poison | poison divided by 1, which is poison |
| the signed minimum by -1 | the signed minimum plus 1 by -1 |
| poison by -1 | 5 by -1 |

Other functions never end, by a loop or a recursion, and must run out of
fuel. Native code runs none of these.
"""

from monk_ir.dialects.core.div import division_ops
from monk_ir.dialects.core.types import int_type
from monk_ir.generate.draw import backend_widths, pick
from monk_ir.generate.program import Expect, Run, arguments
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func
from monk_ir.text.chars import print_symbol

comptime FUEL: UInt64 = 1_000
"""The fuel of a planted run."""


def signed_divisions() -> List[String]:
    """The divisions that overflow on the signed minimum by -1."""
    return ["sdiv", "srem"]


@fieldwise_init
struct FuncRun(Copyable, Movable):
    """A planted function and its run."""

    var func: Func
    """The function."""
    var run: Run
    """Its run."""


def planted(f: Func, var args: List[String], var expect: Expect) -> Run:
    """The run of `f` on `args`, which must end as `expect` says."""
    return Run(print_symbol(f.name), args^, FUEL, expect^, False)


@fieldwise_init
struct Builder(Copyable, Movable):
    """The ops and the type of one planted function."""

    var loc: LocRef
    """The location of every op."""
    var w: UInt32
    """The width of the type."""
    var t: Type
    """The type, `iW`."""

    def constant(self, name: String, v: Int128) -> Op:
        """`%name = const v` of the type."""
        return (
            Op("const", self.loc).attr(Attr.int(v)).result(name, self.t.copy())
        )

    def condition(self, taken: Bool) -> Op:
        """`%c: i1 = const true` or `false`, as `taken` says."""
        return (
            Op("const", self.loc)
            .attr(Attr.word("true" if taken else "false"))
            .result("c", int_type(1))
        )

    def poison(self, name: String) -> Op:
        """`%name = poison` of the type."""
        return Op("poison", self.loc).result(name, self.t.copy())

    def min(self) -> Int128:
        """The signed minimum of the type."""
        return Int128.min >> Int128(128 - Int(self.w))

    def division(
        self, var name: String, ops: List[Op], op: String, a: String, b: String
    ) -> Func:
        """`name`, which runs `ops` and returns `a op b`."""
        var f = Func(name^).result(self.t.copy())
        if a == "x":
            f = f^.param("x", self.t.copy())
        var entry = Block("entry")
        for o in ops:
            entry = entry^.op(o.copy())
        var q = (
            Op(op, self.loc).operand(a).operand(b).result("q", self.t.copy())
        )
        return f^.block(entry^.op(q^).op(Op("ret", self.loc).operand("q")))

    def arm(self, label: String, value: Int128) -> Block:
        """The block `label`, which returns `value`."""
        var r = String("r", label)
        return (
            Block(label)
            .op(self.constant(r, value))
            .op(Op("ret", self.loc).operand(r))
        )

    def branch(self, var name: String, var cond: Op) -> Func:
        """A branch on `cond`, whose two arms return 1 and 0."""
        var test = (
            Op("cond_br", self.loc)
            .operand("c")
            .succ("a", List[String]())
            .succ("b", List[String]())
        )
        return (
            Func(name^)
            .result(self.t.copy())
            .block(Block("entry").op(cond^).op(test^))
            .block(self.arm("a", 1))
            .block(self.arm("b", 0))
        )

    def trap(self, var name: String, taken: Bool) -> Func:
        """A branch on the constant `taken`, whose first arm is
        `unreachable` and whose second returns 0."""
        var test = (
            Op("cond_br", self.loc)
            .operand("c")
            .succ("dead", List[String]())
            .succ("ok", List[String]())
        )
        return (
            Func(name^)
            .result(self.t.copy())
            .block(Block("entry").op(self.condition(taken)).op(test^))
            .block(Block("dead").op(Op("unreachable", self.loc)))
            .block(
                Block("ok")
                .op(self.constant("r", 0))
                .op(Op("ret", self.loc).operand("r"))
            )
        )


def zero_rem(op: String, var kept: String) -> List[String]:
    """The value of a near miss of `op`: 0 for a remainder, else `kept`."""
    if op.endswith("rem"):
        return ["0"]
    return [kept^]


def ub_and_near_miss(mut rng: Rng, k: Int, loc: LocRef) -> List[FuncRun]:
    """A function whose every run hits UB, and its near miss, with their
    runs."""
    var ws = backend_widths()
    var w = ws[1 + pick(rng, len(ws) - 1)]
    var b = Builder(loc, w, int_type(w))
    var ub = String("planted.ub", k)
    var near = String("planted.near", k)
    var x = String(rng.next_u64() % 100)
    var bad: Func
    var good: Func
    var values: List[String]
    var c = rng.below(6)
    if c == 0:
        var taken = rng.one_in(2)
        var cond = b.condition(taken)
        var p = Op("poison", loc).result("c", int_type(1))
        bad = b.branch(ub, p^)
        good = b.branch(near, cond^)
        values = [String("1") if taken else String("0")]
    elif c == 1:
        var divs = division_ops()
        var op = divs[pick(rng, len(divs))][0]
        bad = b.division(ub, [b.constant("d", 0)], op, "x", "d")
        good = b.division(near, [b.constant("d", 1)], op, "x", "d")
        values = zero_rem(op, x)
    elif c == 2:
        var divs = division_ops()
        var op = divs[pick(rng, len(divs))][0]
        bad = b.division(ub, [b.poison("d")], op, "x", "d")
        var ops: List[Op] = [b.poison("p"), b.constant("d", 1)]
        good = b.division(near, ops, op, "p", "d")
        values = ["poison"]
    elif c == 3:
        var signed = signed_divisions()
        var op = signed[pick(rng, len(signed))]
        var low = b.min()
        bad = b.division(
            ub, [b.constant("a", low), b.constant("d", -1)], op, "a", "d"
        )
        good = b.division(
            near, [b.constant("a", low + 1), b.constant("d", -1)], op, "a", "d"
        )
        values = zero_rem(op, String(~low))
    elif c == 5:
        bad = b.trap(ub, True)
        good = b.trap(near, False)
        values = ["0"]
    else:
        var signed = signed_divisions()
        var op = signed[pick(rng, len(signed))]
        bad = b.division(ub, [b.poison("a"), b.constant("d", -1)], op, "a", "d")
        good = b.division(
            near, [b.constant("a", 5), b.constant("d", -1)], op, "a", "d"
        )
        values = zero_rem(op, "-5")
    var bad_args = List[String]()
    for _ in range(len(bad.params)):
        bad_args.append(x)
    var good_args = List[String]()
    for _ in range(len(good.params)):
        good_args.append(x)
    var bad_run = planted(bad, bad_args^, Expect.ub())
    var good_run = planted(good, good_args^, Expect.values(values^))
    return [FuncRun(bad^, bad_run^), FuncRun(good^, good_run^)]


def spin(mut rng: Rng, loc: LocRef) -> List[FuncRun]:
    """One function, or two that call each other, whose every run runs out
    of fuel: a loop that passes a block argument round, or a recursion."""
    var ws = backend_widths()
    var t = int_type(ws[pick(rng, len(ws))])
    var funcs = List[Func]()
    var c = rng.below(3)
    if c == 0:
        funcs.append(spin_loop(t, loc))
    elif c == 1:
        funcs.append(recursive("planted.self", "planted.self", t, loc))
    else:
        funcs.append(recursive("planted.ping", "planted.pong", t, loc))
        funcs.append(recursive("planted.pong", "planted.ping", t, loc))
    var out = List[FuncRun]()
    for f in funcs:
        var args = arguments(rng, f)
        var run = planted(f, args^, Expect.fuel_exhausted())
        out.append(FuncRun(f.copy(), run^))
    return out^


def spin_loop(t: Type, loc: LocRef) -> Func:
    """`planted.spin`: a loop that passes a block argument round."""
    var enter = Op("br", loc).succ("loop", ["x"])
    var step = Op("add", loc).operand("a").operand("a").result("b", t.copy())
    var back = Op("br", loc).succ("loop", ["b"])
    return (
        Func("planted.spin")
        .param("x", t.copy())
        .block(Block("entry").op(enter^))
        .block(Block("loop").param("a", t.copy()).op(step^).op(back^))
    )


def recursive(name: String, callee: String, t: Type, loc: LocRef) -> Func:
    """`name`, which calls `callee` on its parameter and returns what it
    returns."""
    var call = (
        Op("call", loc)
        .attr(Attr.sym(callee))
        .operand("x")
        .result("r", t.copy())
    )
    var ret = Op("ret", loc).operand("r")
    return (
        Func(name)
        .param("x", t.copy())
        .result(t.copy())
        .block(Block("entry").op(call^).op(ret^))
    )
