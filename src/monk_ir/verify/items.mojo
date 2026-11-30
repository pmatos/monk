"""The rules of an item of a dialect's kind (`DialectItem.Valid` in
`lean/Koan/Validation/Rules.lean`, ADR-2026-11-09-1543), in the order of
`DialectItem.problems`: its kind is a word of a dialect, its parameters
are named by distinct names, its types are valid, its attributes can be
written, and a dialect registers its kind and the item obeys that kind's
rule. A kind that no dialect registers has no rule to break. The port of
funk's `verify/items.rs`.
"""

from std.collections import Set

from monk_ir.ir.attr import APP, FLOAT, WORD, Attr
from monk_ir.ir.module import DialectItem
from monk_ir.ir.names import is_dialect_word, is_float_lit, is_name, is_word
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import FuncContext, TypeCheck
from monk_ir.text.chars import quote
from monk_ir.verify.diagnostic import Diagnostic


def check(
    i: DialectItem, fcx: FuncContext, reg: Registry, mut out: List[Diagnostic]
):
    """Checks the item `i` of a dialect's kind, with the symbols of its
    table."""
    if not is_dialect_word(i.kind):
        out.append(
            Diagnostic.at_func(
                i.name,
                String(
                    "the kind ", quote(i.kind), " is not a word of a dialect"
                ),
            )
        )
    for p in i.params:
        if not is_name(p.name):
            out.append(
                Diagnostic.at_func(
                    i.name,
                    String(
                        "the parameter ", value_ref(p.name), " is not a name"
                    ),
                )
            )
    var seen = Set[String]()
    for p in i.params:
        if p.name in seen:
            out.append(
                Diagnostic.at_func(
                    i.name,
                    String(
                        "the item defines ",
                        value_ref(p.name),
                        " more than once",
                    ),
                )
            )
        seen.add(p.name)
    for t in i.types():
        if reg.check_type(t) != TypeCheck.valid():
            out.append(
                Diagnostic.at_func(i.name, "a type of the item is not valid")
            )
            break
    for a in i.attrs:
        if not writable(a):
            out.append(
                Diagnostic.at_func(
                    i.name, "an attribute of the item cannot be written"
                )
            )
            break
    var spec = reg.item_kind(i.kind)
    if spec:
        ref s = spec.value()
        try:
            s.check(s.name, fcx, i)
        except why:
            out.append(
                Diagnostic.at_func(
                    i.name,
                    String(
                        "the item breaks the rule of its kind ",
                        quote(i.kind),
                        ": ",
                        why,
                    ),
                )
            )
    else:
        out.append(
            Diagnostic.at_func(
                i.name,
                String("no dialect registers the kind of item ", quote(i.kind)),
            )
        )


def value_ref(x: String) -> String:
    """A value as the text writes it, as `valueRef` does: `%x`, or
    `%"x y"` when its name is not a name."""
    if is_name(x):
        return String("%", x)
    return String("%", quote(x))


def writable(a: Attr) -> Bool:
    """Whether the text can write an attribute (`Attr.Writable`): each
    word, and each word that it applies, is a word, at any depth."""
    for n in a.nodes:
        if n.kind == WORD or n.kind == APP:
            if not is_word(n.text):
                return False
        elif n.kind == FLOAT:
            if not is_float_lit(n.text):
                return False
    return True
