"""The rules of an external declaration (`Extern.Valid` in
`lean/Koan/Validation/Signature.lean`, ADR-2026-11-09-1547), in the order
of `Extern.problems`: its parameters are named by distinct names, its
types are valid, it holds its attributes in the form the text reads, and
the dialect of each parameter's and result's type allows its attributes.
Its parameters may end in `...`. The port of funk's
`verify/extern_decl.rs`.
"""

from std.collections import Set

from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.module import SymbolTable, attrs_trimmed
from monk_ir.ir.names import is_name
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import SigPlace, TypeCheck
from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.items import value_ref


def check(
    e: Extern, reg: Registry, symbols: SymbolTable, mut out: List[Diagnostic]
):
    """Checks the external declaration `e`, an item of the table
    `symbols`."""
    for p in e.params:
        if not is_name(p.name):
            out.append(
                Diagnostic.at_func(
                    e.name,
                    String(
                        "the parameter ", value_ref(p.name), " is not a name"
                    ),
                )
            )
    var seen = Set[String]()
    for p in e.params:
        if p.name in seen:
            out.append(
                Diagnostic.at_func(
                    e.name,
                    String(
                        "the declaration defines ",
                        value_ref(p.name),
                        " more than once",
                    ),
                )
            )
        seen.add(p.name)
    for t in e.types():
        if reg.check_type(t) != TypeCheck.valid():
            out.append(
                Diagnostic.at_func(
                    e.name, "a type of the declaration is not valid"
                )
            )
            break
    if not attrs_trimmed(e.param_attrs, len(e.params)) or not attrs_trimmed(
        e.result_attrs, len(e.results)
    ):
        out.append(
            Diagnostic.at_func(
                e.name,
                (
                    "the declaration holds the attributes of its parameters or"
                    " results in another form than the text reads"
                ),
            )
        )
    for i in range(len(e.params)):
        if not reg.sig_attrs(
            e.params[i].ty, e.param_attrs_of(i), SigPlace.param(), symbols
        ):
            out.append(
                Diagnostic.at_func(
                    e.name,
                    String(
                        "the attributes of parameter ",
                        value_ref(e.params[i].name),
                        " are not ones its type allows",
                    ),
                )
            )
    for i in range(len(e.results)):
        if not reg.sig_attrs(
            e.results[i],
            e.result_attrs_of(i),
            SigPlace.of_result(len(e.results)),
            symbols,
        ):
            out.append(
                Diagnostic.at_func(
                    e.name,
                    (
                        "the attributes of a result of the declaration are not"
                        " ones its type allows"
                    ),
                )
            )
