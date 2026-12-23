"""A generator of random well-formed modules that are not all valid (pmatos/funk#146):
the entry point of funk's `generate/wellformed.rs`.

The round trip holds for every well-formed module (ADR-2026-10-29-2014,
`Module.WellFormed` in `lean/Koan/Text/RoundTrip.lean`), a larger set than
the valid modules that `valid.module` makes. This generator starts from one
of those and adds what validation rejects but the text can still write and
read back:

- ops that own regions, at any depth up to three, whose blocks hold ops,
  arguments and branches of their own, and some of which name a kind from
  `region_kinds`;
- string attributes and applied attributes, `h()` and `h(1, "s", g(x))`
  among them, on the toy op `TOY_OP`, which decodes with any attributes:
  no core op or type takes one;
- fused locations of no reference and of one;
- blocks that no branch reaches;
- successors whose block or argument the function does not define, and
  calls of symbols that name no function of the module;
- broken location tables (`locs.mojo`), and ops whose location reference
  is in no entry.
- nested modules, up to three deep, each with its own dialect set and the
  functions of a valid module, which validation checks as symbol tables of
  their own (ADR-2026-11-10-1510);
- external declarations whose places take pointers of memories that the
  layout declares and of memories it does not, and, with
  `Dialects.CORE_AND_TOY`, the toy dialect's type `TOY_TYPE`, which the
  module's dialect set may not name (#106);
- items of a kind from `item_kinds`, with parameters, results and
  attributes, which every reader decodes whichever dialect registers the
  kind, and no registry here does (ADR-2026-11-09-1543);
- aggregates' layouts of any numbers, with fields of core integer, float
  and pointer types, repeated or not (ADR-2026-11-16-1546);
- field addresses, `fieldaddr`, of the module's layout or of a symbol that
  names none, of fields of any number, with or without an index
  (`field_addr.mojo`, pmatos/funk#236);
- addresses of globals, `globaladdr`, of the module's global or of a
  symbol that names none, with a pointer of any memory (`global_addr.mojo`,
  #49);
- addresses of functions, `funcaddr`, of the module's function, of its
  external declaration, three times in four called through with
  `call_indirect`, or of a symbol that names none, with a pointer of any memory (`func_addr.mojo`,
  #48, #182);
- globals of any numbers, flags and initializers (ADR-2026-11-09-1546),
  spelled as ADR-2026-11-19-0124 says.

Each new op still decodes (`shaper.mojo`).

With `Dialects.CORE` a module holds only core ops and types, and regions go
on core ops, so `koan-ref`, which parses with the core dialect, reads it
too: the cross-language round trip uses those modules.
`Dialects.CORE_AND_TOY` adds `TOY_OP` and `TOY_TYPE`, which a registry
knows once it registers `toy_dialect`. A module
may name one to three dialects in its dialect set, drawn with repeats, which
the round trips print and read back whatever dialects the reader holds. The
generator is deterministic: one seed gives one module.
"""

from monk_ir.effects import Effects
from monk_ir.generate.draw import name, symbol
from monk_ir.generate.memories import memories
from monk_ir.generate.rng import Rng
from monk_ir.generate.valid import module as valid_module
from monk_ir.generate.wellformed import layout, locs
from monk_ir.generate.wellformed.aggregate import aggregate
from monk_ir.generate.wellformed.field_addr import add_field_addrs
from monk_ir.generate.wellformed.func_addr import (
    add_extern_addr,
    add_func_addrs,
)
from monk_ir.generate.wellformed.global_addr import add_global_addrs
from monk_ir.generate.wellformed.globals import global_item
from monk_ir.generate.wellformed.items import (
    add_dialects,
    dialect_item,
    extern_decl,
    nested,
)
from monk_ir.generate.wellformed.reshape import reshape
from monk_ir.generate.wellformed.shaper import TOY_OP, TOY_TYPE, Shaper
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.body import Block
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Item, Module
from monk_ir.registry.registry import CORE, Dialect
from monk_ir.ir.attr import Type
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes, TypeCheck, TypeSpec


@fieldwise_init
struct Dialects(Equatable, ImplicitlyCopyable, Movable, Writable):
    """The dialects whose ops a generated module holds."""

    var toy: Bool
    """Whether `TOY_OP` is among them."""

    comptime CORE = Dialects(False)
    """The core dialect's ops only."""
    comptime CORE_AND_TOY = Dialects(True)
    """The core dialect's ops and `TOY_OP`."""

    def __eq__(self, other: Dialects) -> Bool:
        """Whether the two are the same dialects."""
        return self.toy == other.toy

    def write_to(self, mut writer: Some[Writer]):
        """Writes the name funk's `Debug` gives: `Core` or
        `CoreAndToy`."""
        writer.write("CoreAndToy" if self.toy else "Core")


def any_decode(name: String, op: OpTypes) raises -> OpShape:
    """`TOY_OP`'s rule: every instance decodes."""
    return OpShape()


def any_effects(name: String, op: OpTypes) -> Effects:
    """Pure: it is not a terminator, and nothing runs it."""
    return Effects.pure()


def toy_type(ty: Type) -> Optional[TypeCheck]:
    """`TOY_TYPE`, with no arguments, is the toy dialect's one type."""
    if ty.name == TOY_TYPE and not ty.args:
        return TypeCheck.valid()
    return None


def toy_dialect() -> Dialect:
    """The test dialect `toy` with its one op, `TOY_OP`, and its one type,
    `TOY_TYPE`, which external declarations take (#106), over the core.
    Test dialects are named `toy`, so their ops and types are `toy.` and a
    word (ADR-2026-11-09-1543)."""
    return (
        Dialect("toy")
        .depends_on(CORE)
        .with_types(TypeSpec(toy_type))
        .op(OpSpec(TOY_OP, any_decode, any_effects))
    )


def module(mut rng: Rng, dialects: Dialects) -> Module:
    """A random well-formed module, which validation often rejects."""
    var m = valid_module(rng)
    if len(m.items) == 0 and not rng.one_in(4):
        var entry = Block(name(rng, False))
        m = m^.func(Func(symbol(rng)).block(entry^))
    var symbols = List[String]()
    for item in m.items:
        match item:
            case .func(f):
                symbols.append(f.name)
            case _:
                pass
    var keys = List[LocRef]()
    for e in m.locs.entries:
        keys.append(e.key)
    var agg: Optional[Aggregate] = None
    if rng.one_in(3):
        agg = aggregate(rng)
    var layouts = List[String]()
    if agg:
        layouts.append(agg.value().name)
    var glob: Optional[Item] = None
    if rng.one_in(3):
        glob = global_item(rng)
    var globals = List[String]()
    if glob:
        match glob.value():
            case .global_(g):
                globals.append(g.name)
            case _:
                pass
    for i in range(len(m.items)):
        match m.items[i]:
            case .func(ref f):
                var s = Shaper(
                    f, symbols, keys, dialects == Dialects.CORE_AND_TOY
                )
                reshape(s, rng, f)
                if len(f.body.blocks) > 0:
                    if not rng.one_in(3):
                        add_field_addrs(s, rng, f, layouts)
                    if rng.one_in(3):
                        add_global_addrs(s, rng, f, globals)
                    if rng.one_in(3):
                        add_func_addrs(s, rng, f)
            case _:
                pass
    if rng.one_in(2):
        locs.add_short_fused(rng, m.locs)
    if rng.one_in(2):
        locs.break_table(rng, m.locs)
    add_dialects(rng, m.dialects)
    layout.add(rng, m.layout)
    if rng.one_in(3):
        var at = Int(rng.below(UInt64(len(m.items) + 1)))
        m.items.insert(at, dialect_item(rng))
    if agg:
        var at = Int(rng.below(UInt64(len(m.items) + 1)))
        m.items.insert(at, Item.aggregate(agg.take()))
    if glob:
        var at = Int(rng.below(UInt64(len(m.items) + 1)))
        m.items.insert(at, glob.take())
    var mems = memories(m.layout)
    var toy = dialects == Dialects.CORE_AND_TOY
    if rng.one_in(4):
        var n = nested(rng, 3, m.nested, mems, toy)
        var idx = m.add_nested(n^)
        m.items.append(Item.module(idx))
    if rng.one_in(3):
        var at = Int(rng.below(UInt64(len(m.items) + 1)))
        var item = extern_decl(rng, mems, toy)
        var decl: Optional[Extern] = None
        match item:
            case .extern_(e):
                decl = e.copy()
            case _:
                pass
        m.items.insert(at, item^)
        add_extern_addr(
            rng,
            m,
            decl.value(),
            symbols,
            keys,
            dialects == Dialects.CORE_AND_TOY,
        )
    return m^
