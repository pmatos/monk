"""The shapes of the external declarations of well-formed modules (#106):
their pointers, of memories that the layout declares and of memories it
does not, and the toy dialect's type, in tables whose dialect sets name the
toy dialect and in tables whose sets do not. The verifier's diagnostics
show that its rules for declarations run on them: that a type of a
declaration names a declared memory (`check_memories`) and only words of
the table's dialect set (`check_words`)."""

from std.collections import Dict

from monk_ir.dialects.core.types import memory
from monk_ir.generate.wellformed.shaper import TOY_TYPE
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.layout import memory as entry
from monk_ir.ir.module import Item, Module
from monk_ir.verify.diagnostic import Diagnostic


@fieldwise_init
struct Table(Copyable, Movable):
    """The external declarations of one symbol table, with whether its
    dialect set names the toy dialect."""

    var externs: List[Extern]
    """The table's declarations."""
    var names_toy: Bool
    """Whether the table's dialect set names `toy`."""


def table(items: List[Item], dialects: List[String]) -> Table:
    """The declarations among `items`, a table's, whose set is
    `dialects`."""
    var out = List[Extern]()
    for item in items:
        match item:
            case .extern_(e):
                out.append(e.copy())
            case _:
                pass
    return Table(out^, "toy" in dialects)


def tables(m: Module) -> List[Table]:
    """The module's own table and each nested module's."""
    var out: List[Table] = [table(m.items, m.dialects)]
    for n in m.nested:
        out.append(table(n.items, n.dialects))
    return out^


def count(m: Module, diagnostics: List[Diagnostic], mut n: Dict[String, Int]):
    """Counts the module's declaration shapes in `n`: a pointer of a memory
    that the layout declares, a diagnostic of a declaration's undeclared
    memory, the toy type in a table whose set names `toy`, and the
    diagnostic of a declaration that writes a word outside its set."""
    var names = List[String]()
    var declared = False
    var toy_in_set = False
    for t in tables(m):
        for e in t.externs:
            names.append(e.name)
            for ty in e.types():
                var k = memory(ty)
                declared = declared or (
                    Bool(k) and Bool(entry(m.layout, k.value()))
                )
                toy_in_set = toy_in_set or (ty.name == TOY_TYPE and t.names_toy)
    var undeclared = False
    var outside = False
    for d in diagnostics:
        var at_extern = Bool(d.func) and d.func.value() in names
        undeclared = undeclared or (
            at_extern and d.message.startswith("a type names memory ")
        )
        outside = outside or d.message.startswith(
            "the declaration writes a word of the dialect "
        )
    n["externs_of_declared_memories"] = n.get(
        "externs_of_declared_memories", 0
    ) + Int(declared)
    n["externs_of_undeclared_memories"] = n.get(
        "externs_of_undeclared_memories", 0
    ) + Int(undeclared)
    n["externs_of_toy_types_in_set"] = n.get(
        "externs_of_toy_types_in_set", 0
    ) + Int(toy_in_set)
    n["externs_outside_the_set"] = n.get("externs_outside_the_set", 0) + Int(
        outside
    )
