"""Functions of a generated program that iterate and then end (pmatos/funk#165): the
port of funk's `generate/bounded.rs`, whose methods of the generator's
`Body` that make ops are in `defined.mojo`.

Random control flow mostly returns at once or never ends, so native code
would rarely run a loop to its end. These functions do. Each takes a counter
as its first parameter, of 8 bits or more, and masks it to a small bound, so
its arguments still choose how long it runs:

- a loop counts up to the bound, passing accumulators round as block
  arguments, and may branch to a join inside its body;
- a recursion, of one function or of two that call each other, goes down
  from the bound to 0, so it is at most 15 deep; half of them return their
  callee's results through a proper tail call (#54).

Most of their ops keep values defined and feed what they return
(`defined`), so that a wrong result in native code shows as a wrong value:
random operands mostly make poison, which any value refines. The rest are
the generator's own ops, and they may call earlier bounded functions. An op
may still make poison, and a division or a branch on it may hit UB: that
makes a run interpreter-only, not invalid.

A function named with `SAFE_PREFIX` holds only ops that stay defined, calls
only functions like itself, and makes at most one call on each path through
an iteration, which bounds its steps. Its runs must return defined values.
"""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.body import Body, Callee
from monk_ir.generate.calls import call
from monk_ir.generate.calls import signature as any_signature
from monk_ir.generate.define import define, value
from monk_ir.generate.defined import binary, compare, const_int, defined
from monk_ir.generate.draw import Widths, backend_widths, pick
from monk_ir.generate.rng import Rng
from monk_ir.generate.valid import marker, start
from monk_ir.generate.wellformed.func_addr import type_attr
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Def, Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Module

comptime SAFE_PREFIX = "safe."
"""The start of the name of a function built to stay defined."""


def masks() -> List[Int128]:
    """The masks of a counter."""
    return [3, 7, 15]


def loop_predicates() -> List[String]:
    """The predicates of a loop's test."""
    return ["slt", "ult", "ne"]


def add(
    mut rng: Rng,
    var module: Module,
    keys: List[LocRef],
    mut safe_names: List[String],
) -> Module:
    """Adds one to three bounded functions, or pairs of them, to `module`.
    The first is built to stay defined, and so is each later one half the
    time. Returns the module, and puts in `safe_names` the names of those
    built to stay defined."""
    var all = List[Callee]()
    var safe_ones = List[Callee]()
    for k in range(Int(1 + rng.below(3))):
        var safe = k == 0 or rng.one_in(2)
        var prefix = String(SAFE_PREFIX) if safe else String("bounded.")
        var done = safe_ones.copy() if safe else all.copy()
        var made = List[Callee]()
        var c = rng.below(4)
        if c <= 1:
            var me = signature(rng, String(prefix, "loop", k))
            module = module^.func(counted_loop(rng, me, done, keys, safe))
            made.append(me^)
        elif c == 2:
            var me = signature(rng, String(prefix, "self", k))
            module = module^.func(recursion(rng, me, me.name, done, keys, safe))
            made.append(me^)
        else:
            var a = signature(rng, String(prefix, "even", k))
            var b = Callee(String(prefix, "odd", k), a.ty.copy())
            module = module^.func(recursion(rng, a, b.name, done, keys, safe))
            module = module^.func(recursion(rng, b, a.name, done, keys, safe))
            made.append(a^)
            made.append(b^)
        if safe:
            safe_ones.extend(made.copy())
        all.extend(made^)
    for c in safe_ones:
        safe_names.append(c.name)
    return module^


def signature(mut rng: Rng, var name: String) -> Callee:
    """A signature whose first parameter is the counter."""
    var me = any_signature(rng, name^, Widths.BACKEND)
    var ws = backend_widths()
    var w = ws[1 + pick(rng, len(ws) - 1)]
    me.ty.params.insert(0, int_type(w))
    return me^


def bound(mut rng: Rng, mut body: Body, counter: String, t: Type) -> String:
    """The counter parameter, masked to a small bound."""
    var ms = masks()
    var mask = const_int(rng, body, ms[pick(rng, len(ms))], t)
    return binary(rng, body, "and", counter, mask, t)


def work(mut rng: Rng, mut body: Body):
    """One to three ops: new values, or calls of earlier bounded
    functions."""
    for _ in range(Int(1 + rng.below(3))):
        if len(body.funcs) > 0 and body.calls_left > 0 and rng.one_in(3):
            body.calls_left -= 1
            call(rng, body)
        else:
            var ws = backend_widths()
            var t = int_type(ws[pick(rng, len(ws))])
            if rng.one_in(2):
                t = body.values[pick(rng, len(body.values))].ty.copy()
            if rng.one_in(4):
                _ = define(rng, body, t)
            else:
                _ = defined(rng, body, t)


def ret(mut rng: Rng, mut body: Body, me: Callee) -> Op:
    """The `ret` of `me`'s results: the last value of each type, or a new
    one."""
    var op = Op("ret", body.loc(rng))
    for t in me.ty.results:
        var have = body.of_type(t)
        var v: String
        if len(have) > 0:
            v = have[len(have) - 1]
        else:
            v = defined(rng, body, t)
        op = op^.operand(v)
    return op^


def counted_loop(
    mut rng: Rng,
    me: Callee,
    done: List[Callee],
    keys: List[LocRef],
    safe: Bool,
) -> Func:
    """A loop that counts from 0 up to the bound, with accumulators as block
    arguments of its header."""
    var body = Body(Widths.BACKEND, safe, keys.copy(), done.copy())
    var f = start(rng, me, body)
    var counter = body.values[0].name
    var t = body.values[0].ty.copy()
    var n = bound(rng, body, counter, t)
    var zero = const_int(rng, body, 0, t)
    var types = me.ty.results.copy()
    if len(types) == 0 or rng.one_in(2):
        var ws = backend_widths()
        types.append(int_type(ws[pick(rng, len(ws))]))
    var args: List[String] = [zero]
    for u in types:
        args.append(value(rng, body, u))
    var enter = Op("br", body.loc(rng)).succ("head", args^)
    var entry = body.take_block("entry", List[Def](), enter^)

    var i = body.fresh_name(rng)
    var params: List[Def] = [Def(i, t.copy())]
    for u in types:
        params.append(Def(body.fresh_name(rng), u.copy()))
    body.values.extend(params.copy())
    var preds = loop_predicates()
    var predicate = preds[pick(rng, len(preds))]
    var go = compare(rng, body, predicate, i, n)
    var test = (
        Op("cond_br", body.loc(rng))
        .operand(go)
        .succ("body", List[String]())
        .succ("exit", List[String]())
    )
    var head = body.take_block("head", params, test^)
    var after_head = body.values.copy()

    body.allow_calls()
    work(rng, body)
    var blocks = List[Block]()
    var latch_params = List[Def]()
    if rng.one_in(2):
        latch_params = diamond(rng, body, i, t, types, blocks)
    work(rng, body)
    var nexts = List[String]()
    for u in types:
        nexts.append(defined(rng, body, u))
    var one = const_int(rng, body, 1, t)
    var next = binary(rng, body, "add", i, one, t)
    var back_args: List[String] = [next]
    back_args.extend(nexts^)
    var back = Op("br", body.loc(rng)).succ("head", back_args^)
    var label = String("body") if len(blocks) == 0 else String("latch")
    var last = body.take_block(label, latch_params, back^)

    body.values = after_head^
    var r = ret(rng, body, me)
    var exit = body.take_block("exit", List[Def](), r^)

    f = f^.block(entry^).block(head^)
    for b in blocks:
        f = f^.block(b.copy())
    return f^.block(last^).block(exit^)


def diamond(
    mut rng: Rng,
    mut body: Body,
    i: String,
    t: Type,
    types: List[Type],
    mut blocks: List[Block],
) -> List[Def]:
    """Ends the loop's body with a branch on the counter's low bit to two
    blocks, which pass a value each to a join. `blocks` gets the body and
    the two arms; the join's parameter is returned and is in scope."""
    var one = const_int(rng, body, 1, t)
    var low = binary(rng, body, "and", i, one, t)
    var zero = const_int(rng, body, 0, t)
    var even = compare(rng, body, "eq", low, zero)
    var branch = (
        Op("cond_br", body.loc(rng))
        .operand(even)
        .succ("then", List[String]())
        .succ("else", List[String]())
    )
    blocks.append(body.take_block("body", List[Def](), branch^))
    var joined = types[pick(rng, len(types))].copy()
    var scope = body.values.copy()
    var labels: List[String] = ["then", "else"]
    for label in labels:
        body.values = scope.copy()
        var v = defined(rng, body, joined)
        var to = Op("br", body.loc(rng)).succ("latch", [v])
        blocks.append(body.take_block(label, List[Def](), to^))
    body.values = scope^
    var v = body.fresh_name(rng)
    body.values.append(Def(v, joined.copy()))
    return [Def(v, joined^)]


def marks_a_result(me: Callee) -> Bool:
    """Whether `me` marks one of its results `sext` or `zext`."""
    for i in range(len(me.ty.results)):
        if len(marker(me.ty.results[i], i + 1)) > 0:
            return True
    return False


def recursion(
    mut rng: Rng,
    me: Callee,
    callee: String,
    done: List[Callee],
    keys: List[LocRef],
    safe: Bool,
) -> Func:
    """A recursion that goes down from the bound to 0, calling `callee`,
    which has `me`'s type: `me` itself, or the function it alternates
    with."""
    var body = Body(Widths.BACKEND, safe, keys.copy(), done.copy())
    var f = start(rng, me, body)
    var counter = body.values[0].name
    var t = body.values[0].ty.copy()
    var d = bound(rng, body, counter, t)
    var zero = const_int(rng, body, 0, t)
    var go = compare(rng, body, "sgt", d, zero)
    var test = (
        Op("cond_br", body.loc(rng))
        .operand(go)
        .succ("rec", List[String]())
        .succ("base", List[String]())
    )
    var entry = body.take_block("entry", List[Def](), test^)
    var after_entry = body.values.copy()

    body.allow_calls()
    work(rng, body)
    var r = ret(rng, body, me)
    var base = body.take_block("base", List[Def](), r^)

    body.values = after_entry^
    var one = const_int(rng, body, 1, t)
    var next = binary(rng, body, "sub", d, one, t)
    # Half of these recursions are proper tail calls (#54): the callee's
    # results are the function's own, so it returns in the caller's frame
    # instead of the caller returning its call. The callee has the function's
    # own type, so it takes these arguments and its stack arguments fit the
    # function's incoming area exactly. Half of those pick the callee through
    # its `funcaddr`, unless the function marks a result (#248).
    if rng.one_in(2):
        var tail: Op
        if rng.one_in(2) and not marks_a_result(me):
            var loc = body.loc(rng)
            var p = body.result_of(
                rng, Op("funcaddr", loc).attr(Attr.sym(callee)), ptr_type(0)
            )
            _ = body.values.pop()
            var params = List[Attr]()
            for param in me.ty.params:
                params.append(type_attr(param))
            tail = (
                Op("tail_call_indirect", loc)
                .attr(Attr.app("params", params))
                .operand(p)
                .operand(next)
            )
        else:
            tail = (
                Op("tail_call", body.loc(rng))
                .attr(Attr.sym(callee))
                .operand(next)
            )
        for k in range(1, len(me.ty.params)):
            tail = tail^.operand(value(rng, body, me.ty.params[k]))
        var rec = body.take_block("rec", List[Def](), tail^)
        return f^.block(entry^).block(base^).block(rec^)
    var op = Op("call", body.loc(rng)).attr(Attr.sym(callee)).operand(next)
    for k in range(1, len(me.ty.params)):
        var a = value(rng, body, me.ty.params[k])
        op = op^.operand(a)
    for u in me.ty.results:
        var n = body.fresh_name(rng)
        op = op^.result(n, u.copy())
        body.values.append(Def(n, u.copy()))
    body.ops.append(op^)
    body.allow_calls()
    work(rng, body)
    var r2 = ret(rng, body, me)
    var rec = body.take_block("rec", List[Def](), r2^)

    return f^.block(entry^).block(base^).block(rec^)
