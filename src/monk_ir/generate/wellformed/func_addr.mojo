"""Addresses of functions that the text writes and reads back, whether or
not validation accepts them (#48): `funcaddr` of a function of the module,
of its external declaration, through which a `call_indirect` may call, or
of a symbol that names none, with a pointer result of memory 0 or of any
other memory, in blocks at any depth, of the module's functions and of its
nested modules'. The port of funk's `generate/wellformed/func_addr.rs`.
"""

from monk_ir.dialects.core.types import MAX_MEMORY, core_type, ptr_type
from monk_ir.generate.draw import pick, symbol
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.field_addr import place
from monk_ir.generate.wellformed.shaper import Shaper
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Op
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Module


def add_func_addrs(mut s: Shaper, mut rng: Rng, mut f: Func):
    """Adds one or two `funcaddr` ops to blocks of `f` at any depth; `f`
    must have a block."""
    for _ in range(Int(1 + rng.below(2))):
        var op = func_addr(s, rng)
        place(rng, f.body, op^)


def func_addr(mut s: Shaper, mut rng: Rng) -> Op:
    """`funcaddr` of a function of the table three times in four when it
    has one, else of any symbol, with a pointer result of memory 0 three
    times in four and of any other memory otherwise."""
    var func: String
    if len(s.symbols) > 0 and not rng.one_in(4):
        func = s.symbols[pick(rng, len(s.symbols))]
    else:
        func = symbol(rng)
    var k = rng.below(4)
    var n: UInt32
    if k <= 2:
        n = 0
    elif rng.one_in(2):
        n = 1 + UInt32(rng.below(3))
    else:
        n = MAX_MEMORY
    var op = Op("funcaddr", s.loc(rng)).attr(Attr.sym(func^))
    op.results.append(s.define_pointer(rng, n))
    return op^


def add_extern_addr(
    mut rng: Rng,
    mut m: Module,
    decl: Extern,
    symbols: List[String],
    keys: List[LocRef],
    toy: Bool,
):
    """`funcaddr` of the external declaration `decl` in a block of a
    function of `m` that has one, and three times in four a `call_indirect`
    through it with `decl`'s parameter and result types (#48, #182). It
    draws only after every other draw of the module, so a module without
    the declaration is the one the seed gave before."""
    var with_blocks = List[Int]()
    for i in range(len(m.items)):
        match m.items[i]:
            case .func(f):
                if len(f.body.blocks) > 0:
                    with_blocks.append(i)
            case _:
                pass
    if len(with_blocks) == 0:
        return
    match m.items[with_blocks[pick(rng, len(with_blocks))]]:
        case .func(ref f):
            var s = Shaper(f, symbols, keys, toy)
            take_every_name(s, f)
            var addr = Op("funcaddr", s.loc(rng)).attr(Attr.sym(decl.name))
            var p = s.define_pointer(rng, 0)
            addr.results.append(p.copy())
            place(rng, f.body, addr^)
            if not rng.one_in(4):
                place(rng, f.body, call_through(s, rng, decl, p.name))
        case _:
            pass


def take_every_name(mut s: Shaper, f: Func):
    """Marks as taken every value name of `f` at any depth, defined or used,
    so that a fresh name neither redefines a value nor defines one that the
    function leaves undefined."""
    var bs = f.body.blocks.copy()
    for r in f.body.inner:
        bs.extend(r.blocks.copy())
    for b in bs:
        for d in b.params:
            s.taken.append(d.name)
        for o in b.ops:
            for d in o.results:
                s.taken.append(d.name)
            for v in o.operands:
                s.taken.append(v)
            for succ in o.succs:
                for v in succ.args:
                    s.taken.append(v)


def call_through(mut s: Shaper, mut rng: Rng, decl: Extern, p: String) -> Op:
    """`call_indirect` through the pointer `p` with `decl`'s result types,
    a `ptr` for each that is not a core type, on one value per parameter of
    `decl`: one of the parameter's type when the function defines one, else
    one of any core type it defines, else `p`, and when `decl` is variadic,
    in one draw of two, one or two more values of core types. Its `params` spell the values' types, as decoding
    requires, so they are `decl`'s exactly when the function has values of
    them."""
    var op = Op("call_indirect", s.loc(rng)).operand(p)
    var params = List[Attr]()
    for d in decl.params:
        var same = List[Int]()
        var core = List[Int]()
        for i in range(len(s.values)):
            if s.values[i].ty == d.ty:
                same.append(i)
            if core_type(s.values[i].ty):
                core.append(i)
        var ty = ptr_type(0)
        var name = p
        if len(same) > 0 or len(core) > 0:
            var k: Int
            if len(same) > 0:
                k = same[pick(rng, len(same))]
            else:
                k = core[pick(rng, len(core))]
            ty = s.values[k].ty.copy()
            name = s.values[k].name
        op.operands.append(name^)
        params.append(type_attr(ty))
    if decl.variadic and rng.one_in(2):
        var core = List[Int]()
        for i in range(len(s.values)):
            if core_type(s.values[i].ty):
                core.append(i)
        for _ in range(Int(1 + rng.below(2))):
            var ty = ptr_type(0)
            var name = p
            if len(core) > 0:
                var k = core[pick(rng, len(core))]
                ty = s.values[k].ty.copy()
                name = s.values[k].name
            op.operands.append(name^)
            params.append(type_attr(ty))
    var results = List[Attr]()
    for t in decl.results:
        # A signature spells core types alone, so a result of another
        # dialect's type (#106) is a `ptr` here.
        var ty = t.copy() if core_type(t) else ptr_type(0)
        results.append(type_attr(ty))
        op.results.append(s.define(rng, ty^))
    op.attrs.append(Attr.app("params", params))
    op.attrs.append(Attr.app("results", results))
    return op^


def type_attr(ty: Type) -> Attr:
    """The attribute that spells the core type `ty` in a signature."""
    if ty.args:
        return Attr.app(ty.name, ty.args.value())
    return Attr.word(ty.name)
