"""The rules of a module's dialect sets (ADR-2026-11-10-1306): the part
of `SymbolTable.Valid` about the set, in `lean/Koan/Validation/Rules.lean`,
and `SymbolTable.InDialectSet`, in `lean/Koan/Validation/DialectSet.lean`.
Each symbol table, the module's own and each nested module's, keeps to its
own set (ADR-2026-11-10-1510). The port of funk's `verify/dialect_set.rs`.

The set names each dialect once, by a word, and names only registered
dialects other than the core, which every module holds. Every word that
the module writes names the core or a dialect of its set: each op's name,
the words of its attributes and the kinds of its regions, and the words of
each type that a function states, at any depth. A function that writes a
word of another dialect gets one diagnostic, which names the first such
dialect in the spec's order: the function's result types, its parameters'
types, the types that each block defines, then each op's name, attributes
and region kinds. An item of a dialect's kind writes the words of its kind,
of its types and of its attributes (ADR-2026-11-09-1543), and gets one
diagnostic in the same way, in the order of `DialectItem.wordDialects`.
"""

from std.collections import Set

from monk_ir.ir.attr import APP, WORD, Attr, Type
from monk_ir.ir.body import BLOCK
from monk_ir.ir.module import DialectItem, Func, Module
from monk_ir.ir.names import is_word, word_dialect
from monk_ir.registry.registry import Registry
from monk_ir.text.chars import quote
from monk_ir.verify.diagnostic import Diagnostic


def check_names(dialects: List[String], mut out: List[Diagnostic]):
    """The rules of a table's set itself, which are `SymbolTable.Valid`'s:
    each name is a word, named once."""
    for x in dialects:
        if not is_word(x):
            out.append(
                Diagnostic.module(
                    String(
                        "the dialect set names ",
                        quote(x),
                        ", which is not a word",
                    )
                )
            )
    var seen = Set[String]()
    for x in dialects:
        if x in seen:
            out.append(
                Diagnostic.module(
                    String("the dialect set names ", x, " more than once")
                )
            )
        seen.add(x)


def check_words(m: Module, t: Int, reg: Registry, mut out: List[Diagnostic]):
    """The rule of the set of the table `t` over the table's words,
    `SymbolTable.InDialectSet`."""
    ref dialects = m.dialects_of(t)
    ref items = m.items_of(t)
    for x in dialects:
        if not reg.is_extension(x):
            out.append(
                Diagnostic.module(
                    String(
                        "the dialect set names ",
                        x,
                        ", which is not a known dialect",
                    )
                )
            )
    for item in items:
        match item:
            case .func(f):
                var x = first_outside(f, dialects)
                if x:
                    out.append(
                        Diagnostic.at_func(
                            f.name,
                            String(
                                "the function writes a word of the dialect ",
                                x.value(),
                                (
                                    ", which the module's dialect set does not"
                                    " name"
                                ),
                            ),
                        )
                    )
            case _:
                pass
    for item in items:
        match item:
            case .dialect(i):
                var x = item_outside(i, dialects)
                if x:
                    out.append(
                        Diagnostic.at_func(
                            i.name,
                            String(
                                "the item writes a word of the dialect ",
                                x.value(),
                                (
                                    ", which the module's dialect set does not"
                                    " name"
                                ),
                            ),
                        )
                    )
            case _:
                pass
    for item in items:
        match item:
            case .aggregate(a):
                var x = in_types(a.types(), dialects)
                if x:
                    out.append(
                        Diagnostic.at_func(
                            a.name,
                            String(
                                "the layout writes a word of the dialect ",
                                x.value(),
                                (
                                    ", which the module's dialect set does not"
                                    " name"
                                ),
                            ),
                        )
                    )
            case _:
                pass
    for item in items:
        match item:
            case .extern_(e):
                var x = in_types(e.types(), dialects)
                if x:
                    out.append(
                        Diagnostic.at_func(
                            e.name,
                            String(
                                "the declaration writes a word of the dialect ",
                                x.value(),
                                (
                                    ", which the module's dialect set does not"
                                    " name"
                                ),
                            ),
                        )
                    )
            case _:
                pass


def outside(w: String, declared: List[String]) -> Optional[String]:
    """The dialect that the word `w` names, if it is not the core and not
    in `declared`."""
    var x = word_dialect(w)
    if x and x.value() not in declared:
        return x
    return None


def item_outside(i: DialectItem, declared: List[String]) -> Optional[String]:
    """The first dialect, outside `declared`, that a word of the item `i`
    names: its kind's, then those of its types, then those of its
    attributes."""
    var x = outside(i.kind, declared)
    if x:
        return x
    x = in_types(i.types(), declared)
    if x:
        return x
    return in_attrs(i.attrs, declared)


def first_outside(f: Func, declared: List[String]) -> Optional[String]:
    """The first dialect, outside `declared`, that a word of `f` names.
    Every type comes before every op in the spec's order, so one walk of the
    blocks returns at the first type outside, and otherwise gives the first
    op word outside that it met."""
    var sig = f.results.copy()
    for p in f.params:
        sig.append(p.ty.copy())
    var x = in_types(sig, declared)
    if x:
        return x
    var first_op: Optional[String] = None
    for part in f.body.parts():
        if part.kind != BLOCK:
            continue
        var b = f.body.block_at(part.region, part.block)
        var defs = List[Type]()
        for d in b.params:
            defs.append(d.ty.copy())
        for o in b.ops:
            for d in o.results:
                defs.append(d.ty.copy())
        x = in_types(defs, declared)
        if x:
            return x
        if first_op:
            continue
        for o in b.ops:
            first_op = op_outside(f, o.name, o.attrs, o.regions, declared)
            if first_op:
                break
    return first_op


def op_outside(
    f: Func,
    name: String,
    attrs: List[Attr],
    regions: List[Int],
    declared: List[String],
) -> Optional[String]:
    """The first dialect, outside `declared`, that an op's name, its
    attributes or its regions' kinds name."""
    var x = outside(name, declared)
    if x:
        return x
    x = in_attrs(attrs, declared)
    if x:
        return x
    for r in regions:
        var k = f.body.region_kind(r)
        if k:
            x = outside(k.value(), declared)
            if x:
                return x
    return None


def in_types(tys: List[Type], declared: List[String]) -> Optional[String]:
    """The first dialect, outside `declared`, for a word of the types
    `tys`."""
    for t in tys:
        var x = in_type(t, declared)
        if x:
            return x
    return None


def in_type(ty: Type, declared: List[String]) -> Optional[String]:
    """The first dialect, outside `declared`, for a word of the type
    `ty`."""
    var x = outside(ty.name, declared)
    if x:
        return x
    if ty.args:
        return in_attrs(ty.args.value(), declared)
    return None


def in_attrs(attrs: List[Attr], declared: List[String]) -> Optional[String]:
    """The first dialect, outside `declared`, for a word of `attrs`, in
    the order the text writes them, at any depth."""
    for a in attrs:
        for n in a.nodes:
            if n.kind == WORD or n.kind == APP:
                var x = outside(n.text, declared)
                if x:
                    return x
    return None
