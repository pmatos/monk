"""A generator of random valid modules, for property tests and for the
cross-checks with the Lean side (pmatos/funk#10, pmatos/funk#13): the port of funk's
`generate.rs`, whose draws are in `draw.mojo` and whose `Body` is in
`body.mojo` and `define.mojo`.

The modules are valid, so they are well formed (ADR-2026-10-29-2014), and
every number in them is within its limit. They cover quoted symbols, `true`
and `false`, constants at the bounds of their widths, every kind of
location, and functions with zero, one and several results, of one block or
of several, with loops and block arguments (`blocks.mojo`). The ops are the
ops of the core dialect on integers that the registry has: `const`, `add`,
`sub` and `mul` with each combination of their flags, `freeze`, `poison`,
the bitwise ops `and`, `or` and `xor`, the shifts `shl`, `lshr` and `ashr`,
the width changes `zext`, `sext` and `trunc` between valid pairs of widths,
`sdiv` and `udiv` with and without `exact`, `srem`, `urem`, `icmp` with
each predicate on two values of any one type, `select` at any type, the
branches `br` and `cond_br`, `ret`, `unreachable` in a trap block that a
branch may go to, and `call` of any function of the module, the caller
itself included, with any number of arguments and results (`calls.mojo`).
A module of any widths also has a data layout and aggregates' layouts
(`memories.mojo`), and its blocks hold pointer and memory ops on them:
`alloca`, `ptradd`, `fieldaddr`, `load`, `store`, `memcpy`, `memmove` and
`memset` (`pointers.mojo`, #97). Every other value is an integer: the
float types, float constants, `fcmp` and the float arithmetic
(pmatos/funk#229) are not generated, but for the types that an allocation or
a field holds. A division may be by zero, a run may reach `unreachable`, a
memory access may be out of bounds, and a loop or a recursion may never end:
that is UB or a run out of fuel, not invalid, and no check runs these
modules. The
generator is deterministic: one seed gives one module.

`program.mojo` builds on it the programs that the differential harness runs
(pmatos/funk#165), and adds to them float functions (`floats.mojo`, pmatos/funk#219).

`wellformed/` builds on it a generator of well-formed modules that are not
all valid, for the round trips over that larger set (pmatos/funk#146).
"""

from monk_ir.dialects.core.types import int_width
from monk_ir.generate.blocks import build
from monk_ir.generate.body import Body, Callee
from monk_ir.generate.calls import signature
from monk_ir.generate.draw import Widths, loc_table, symbol
from monk_ir.generate.memories import aggregates, layout
from monk_ir.generate.rng import Rng
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Def
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.globals import EXPORTED
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Item, Module


def module(mut rng: Rng) -> Module:
    """A random valid module, of any widths."""
    return module_of(rng, Widths.ANY)


def named(funcs: List[Callee], s: String) -> Bool:
    """Whether a function of `funcs` has the symbol `s`."""
    for f in funcs:
        if f.name == s:
            return True
    return False


def module_of(mut rng: Rng, widths: Widths) -> Module:
    """A random valid module whose types take `widths`. With
    `Widths.BACKEND` it has at least one function, and neither memories
    nor memory ops, so it draws as before they came: the harness runs those
    modules natively."""
    var locs = loc_table(rng)
    var keys = List[LocRef]()
    for e in locs.entries:
        keys.append(e.key)
    var m = Module()
    m.locs = locs^
    var funcs = List[Callee]()
    var count: UInt64
    if widths == Widths.BACKEND:
        count = 1 + rng.below(4)
    else:
        count = rng.below(4)
    for _ in range(Int(count)):
        var s = symbol(rng)
        while named(funcs, s):
            s = symbol(rng)
        funcs.append(signature(rng, s^, widths))
    var aggs = List[Aggregate]()
    var taken = List[String]()
    for f in funcs:
        taken.append(f.name)
    if widths != Widths.BACKEND:
        m.layout = layout(rng)
        aggs = aggregates(rng, m.layout, taken)
    for k in range(len(funcs)):
        m = m^.func(func(rng, funcs, k, keys, widths, m.layout, aggs))
    var decl: Optional[Extern] = None
    if len(m.items) > 0:
        match m.items[0]:
            case .func(first):
                decl = declaration(first, funcs, taken)
            case _:
                pass
    if decl:
        m.items.append(Item.extern_(decl.take()))
    for a in aggs:
        m.items.append(Item.aggregate(a.copy()))
    return m^


def declaration(
    first: Func, funcs: List[Callee], taken: List[String]
) -> Extern:
    """An external declaration beside the functions, which draws nothing
    from the generator, so the functions are those of the same seed without
    it: the signature of the first function `first`, with its markers, under
    a symbol that no function or aggregate's layout, `taken`, has, and
    variadic when the module has two functions or more
    (ADR-2026-11-09-1547). No op calls it: a call to a declaration waits on
    the external call rule (#51)."""
    var name = String(first.name, ".ext")
    while name in taken:
        name += "x"
    var e = Extern(name^)
    e.params = first.params.copy()
    e.param_attrs = first.param_attrs.copy()
    e.results = first.results.copy()
    e.result_attrs = first.result_attrs.copy()
    e.variadic = len(funcs) >= 2
    return e^


def func(
    mut rng: Rng,
    funcs: List[Callee],
    k: Int,
    keys: List[LocRef],
    widths: Widths,
    layout: List[MemLayout],
    aggs: List[Aggregate],
) -> Func:
    """The `k`-th function of `funcs`, with the type chosen for it. With
    any widths, its blocks may hold memory ops on the memories that `layout`
    declares and with the aggregates' layouts `aggs`."""
    var body = Body(widths, False, keys.copy(), funcs.copy())
    if widths != Widths.BACKEND:
        body.with_memories(layout, aggs)
    var f = start(rng, funcs[k], body)
    # Exercise both linkages without changing the functions drawn from a seed.
    if k % 2 == 1:
        f.linkage = EXPORTED
    return build(rng, body, f^)


def start(mut rng: Rng, me: Callee, mut body: Body) -> Func:
    """The function `me`, with its parameters and results but no blocks;
    `body`, which has no values yet, now holds its parameters."""
    var f = Func(me.name)
    for i in range(len(me.ty.params)):
        ref t = me.ty.params[i]
        var n = body.fresh_name(rng)
        body.values.append(Def(n, t.copy()))
        f = f^.marked_param(n, t.copy(), marker(t, i))
    for i in range(len(me.ty.results)):
        ref t = me.ty.results[i]
        f = f^.marked_result(t.copy(), marker(t, i + 1))
    return f^


def marker(t: Type, i: Int) -> List[Attr]:
    """The extension marker of the `i`-th place of a signature whose type is
    `t`: none, `sext` or `zext` in turn on an integer narrower than 32 bits
    (ADR-2026-11-09-1547), and none on any other type. It draws nothing from
    the generator, so the modules are those of the same seed without
    markers."""
    var w = int_width(t)
    if not w or w.value() >= 32:
        return List[Attr]()
    if i % 3 == 1:
        return [Attr.word("sext")]
    if i % 3 == 2:
        return [Attr.word("zext")]
    return List[Attr]()
