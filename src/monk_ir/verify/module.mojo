"""The verifier: every rule of `Module.Valid` (`lean/Koan/Validation/`),
with each dialect's own rules through the registry and the rules of the data
layout, and the rule of the module's dialect sets, `Module.InDialectSet`,
for each symbol table of the module: its own and that of each nested
module, at any depth. The port of funk's `verify/mod.rs`.

A module that parsed can still be invalid, and the IR can hold what no text
can, such as an ill-typed op that a pass made, so the verifier checks types
too. It reports every broken rule it finds, each as a `Diagnostic` that
names where the rule broke and carries the IR location of the op.
"""

from std.collections import Set

from monk_ir.ir.module import OWN, Module, SymbolTable, item_name
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import FuncContext, MemEntries, OpContext
from monk_ir.text.chars import print_symbol
from monk_ir.verify import aggregate, dialect_set, extern_decl, func, globals
from monk_ir.verify import items as dialect_items
from monk_ir.verify import layout, locs
from monk_ir.verify.diagnostic import Diagnostic


def verify(m: Module, reg: Registry) -> List[Diagnostic]:
    """Checks `m` against every rule of validation, and against the rule of
    its dialect sets (`Module.InDialectSet`). An empty list means that the
    module is valid and keeps to its dialect sets.

    The module is checked one symbol table at a time (ADR-2026-11-10-1510):
    its own, then that of each nested module, at any depth, each with its
    own symbols and dialect set and the module's one location table and
    data layout. The diagnostics come in the spec's order: the location
    table, each table's problems (`SymbolTable.problems`), the layout's
    entries (`DataLayout.problems`), the memories that each table's types
    name (`SymbolTable.memoryProblems`), each table's aggregates' layouts
    (`Aggregate.problems`), each table's globals (`Global.problems`),
    then each table's dialect set (`SymbolTable.setProblems`). A problem in
    a nested module names its function, as one at the top level does."""
    var keys = Set[UInt32]()
    for e in m.locs.entries:
        keys.add(e.key.value)
    var out = List[Diagnostic]()
    for s in locs.check(m.locs, keys):
        out.append(Diagnostic.module(s))
    var tables = m.tables()
    for t in tables:
        check_table(m, t, keys, reg, out)
    layout.check_entries(m.layout, out)
    for t in tables:
        layout.check_memories(m, t, reg, out)
    for t in tables:
        aggregate.check(m, t, reg, out)
    for t in tables:
        globals.check(m, t, out)
    for t in tables:
        dialect_set.check_words(m, t, reg, out)
    return out^


def check_table(
    m: Module,
    t: Int,
    keys: Set[UInt32],
    reg: Registry,
    mut out: List[Diagnostic],
):
    """The rules of one symbol table (`SymbolTable.Valid`): each symbol
    names one item, each function is valid against the table's own symbols,
    each item of a dialect's kind is valid with them, each external
    declaration is valid, and the dialect set names each dialect once, by a
    word."""
    ref items = m.items_of(t)
    var seen = Set[String]()
    for item in items:
        var name = item_name(item, m.nested)
        if name in seen:
            out.append(
                Diagnostic(
                    String(
                        "the symbol ",
                        print_symbol(name),
                        " names more than one item",
                    ),
                    Optional(name.copy()),
                    None,
                    None,
                    None,
                )
            )
        seen.add(name)
    var symbols = SymbolTable(items, m.nested)
    var fcx = FuncContext(symbols.copy(), MemEntries(m.layout.copy()))
    var target = m.target.copy() if t == OWN else m.nested[t].target.copy()
    var ocx = OpContext(symbols^, String(), [], target^)
    for item in items:
        match item:
            case .func(f):
                func.check(f, ocx, fcx, keys, reg, out)
            case _:
                pass
    for item in items:
        match item:
            case .dialect(i):
                dialect_items.check(i, fcx, reg, out)
            case _:
                pass
    for item in items:
        match item:
            case .extern_(e):
                extern_decl.check(e, reg, ocx.symbols, out)
            case _:
                pass
    dialect_set.check_names(m.dialects_of(t), out)
