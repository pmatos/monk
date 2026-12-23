"""The items beside functions that a well-formed module holds: items of a
dialect's kind, dialect sets and modules nested in it, whose items include
aggregates' layouts, field addresses and globals. The port of funk's
`generate/wellformed/items.rs`.
"""

from monk_ir.dialects.core.types import MAX_MEMORY, int_type, ptr_type
from monk_ir.generate.draw import Widths, pick, symbol, width
from monk_ir.generate.rng import Rng
from monk_ir.generate.valid import module
from monk_ir.generate.wellformed.aggregate import aggregate
from monk_ir.generate.wellformed.attr import attr
from monk_ir.generate.wellformed.field_addr import add_field_addrs
from monk_ir.generate.wellformed.func_addr import add_func_addrs
from monk_ir.generate.wellformed.global_addr import add_global_addrs
from monk_ir.generate.wellformed.globals import global_item
from monk_ir.generate.wellformed.shaper import (
    TOY_TYPE,
    Shaper,
    fresh,
    item_kinds,
)
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Def
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import DialectItem, Item, NestedModule, trim_attrs


def dialect_item(mut rng: Rng) -> Item:
    """An item of a kind from `item_kinds`, with up to two parameters, two
    results of core types and three attributes."""
    var kinds = item_kinds()
    var kind = kinds[pick(rng, len(kinds))]
    var i = DialectItem(kind^, symbol(rng))
    var taken = List[String]()
    for _ in range(Int(rng.below(3))):
        var t = int_type(width(rng, Widths.ANY))
        i.params.append(Def(fresh(rng, taken), t^))
    for _ in range(Int(rng.below(3))):
        i.results.append(int_type(width(rng, Widths.ANY)))
    for _ in range(Int(rng.below(4))):
        i.attrs.append(attr(rng, 0))
    return Item.dialect(i^)


def marks(mut rng: Rng) -> List[Attr]:
    """Up to two attributes of a place of a declaration's signature, which
    may or may not be the core's markers."""
    var out = List[Attr]()
    for _ in range(Int(rng.below(3))):
        var k = rng.below(3)
        if k == 0:
            out.append(Attr.word("sext"))
        elif k == 1:
            out.append(Attr.word("zext"))
        else:
            out.append(attr(rng, 0))
    return out^


def decl_type(mut rng: Rng, mems: List[UInt32], toy: Bool) -> Type:
    """The type of a place of a declaration's signature (#106): with `toy`,
    `TOY_TYPE` one time in six, which the module's dialect set may or may
    not name; otherwise a pointer one time in three, of a memory of `mems`,
    which the module's layout declares, or of any memory, which it most
    often does not; and else an integer of any width."""
    if toy and rng.one_in(6):
        return Type.word(TOY_TYPE)
    if rng.one_in(3):
        if rng.one_in(2):
            return ptr_type(mems[pick(rng, len(mems))])
        return ptr_type(UInt32(rng.below(UInt64(MAX_MEMORY) + 1)))
    return int_type(width(rng, Widths.ANY))


def extern_decl(mut rng: Rng, mems: List[UInt32], toy: Bool) -> Item:
    """An external declaration with up to three parameters and two results
    of the types of `decl_type`, each with up to two attributes that may or
    may not be the core's markers, ending in `...` or not
    (ADR-2026-11-09-1547)."""
    var e = Extern(symbol(rng))
    var taken = List[String]()
    var param_attrs = List[List[Attr]]()
    for _ in range(Int(rng.below(4))):
        var t = decl_type(rng, mems, toy)
        e.params.append(Def(fresh(rng, taken), t^))
        param_attrs.append(marks(rng))
    var result_attrs = List[List[Attr]]()
    for _ in range(Int(rng.below(3))):
        e.results.append(decl_type(rng, mems, toy))
        result_attrs.append(marks(rng))
    e.param_attrs = trim_attrs(param_attrs^)
    e.result_attrs = trim_attrs(result_attrs^)
    e.variadic = rng.one_in(2)
    return Item.extern_(e^)


def add_dialects(mut rng: Rng, mut dialects: List[String]):
    """Names one to three dialects, drawn with repeats, in one draw of
    four."""
    if rng.one_in(4):
        var names: List[String] = ["toy", "gpu", "x_1"]
        for _ in range(Int(rng.below(3)) + 1):
            dialects.append(names[pick(rng, len(names))])


def nested(
    mut rng: Rng,
    depth: UInt32,
    mut all: List[NestedModule],
    mems: List[UInt32],
    toy: Bool,
) -> NestedModule:
    """A nested module at most `depth` deep: the functions of a valid
    module, then, in one draw of three, a module nested in it, which goes in
    `all`, the nested modules of the module that holds them all. Its
    external declaration takes the types of `decl_type`, with the memories
    `mems` that the layout of the module that holds them all declares."""
    var n = NestedModule(symbol(rng))
    add_dialects(rng, n.dialects)
    n.items = module(rng).items.copy()
    if rng.one_in(3):
        n.items.append(dialect_item(rng))
    if rng.one_in(3):
        n.items.append(Item.aggregate(aggregate(rng)))
    if rng.one_in(3):
        n.items.append(global_item(rng))
    add_addresses(rng, n.items)
    if depth > 1 and rng.one_in(3):
        var child = nested(rng, depth - 1, all, mems, toy)
        all.append(child^)
        n.items.append(Item.module(len(all) - 1))
    if rng.one_in(3):
        n.items.append(extern_decl(rng, mems, toy))
    return n^


def add_addresses(mut rng: Rng, mut items: List[Item]):
    """Adds `fieldaddr` ops to two in three of the functions of `items`, a
    nested module's, which may name the layouts of `items`, `globaladdr` ops
    to one in two, which may name the globals of `items`, and `funcaddr`
    ops to one in two, which may name the functions of `items`. One in
    three for each of the last two left them in only about a tenth of the
    modules, and in fewer for some seeds once the valid modules drew
    memories (#97)."""
    var symbols = List[String]()
    var layouts = List[String]()
    var globals = List[String]()
    for item in items:
        match item:
            case .func(f):
                symbols.append(f.name)
            case .aggregate(a):
                layouts.append(a.name)
            case .global_(g):
                globals.append(g.name)
            case _:
                pass
    for i in range(len(items)):
        match items[i]:
            case .func(ref f):
                if len(f.body.blocks) == 0:
                    continue
                var s = Shaper(f, symbols, List[LocRef](), False)
                if not rng.one_in(3):
                    add_field_addrs(s, rng, f, layouts)
                if rng.one_in(2):
                    add_global_addrs(s, rng, f, globals)
                if rng.one_in(2):
                    add_func_addrs(s, rng, f)
            case _:
                pass
