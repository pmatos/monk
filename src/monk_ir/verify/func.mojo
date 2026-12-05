"""The rules of a function (`Func.Valid` in
`lean/Koan/Validation/Rules.lean`). The port of funk's `verify/func.rs`.

A function is valid when its body is a region of the core's kind, its entry
block declares no arguments of its own, every block is reachable from the
entry (ADR-2026-10-30-0817), its labels and value names are unique, every
name and label is one or more name characters, every type it states is
valid, every block holds an op, every op is valid, every op inside a region
of an op obeys the general rules, and the function obeys each registered
dialect's rule over a whole function, and its signature is not variadic and
carries only the attributes that the dialect of each parameter's and
result's type allows. Names and labels are checked at any depth, in the
blocks of ops' regions too; the rule of a region's kind checks the rest of
a region (ADR-2026-11-10-1941).
"""

from std.collections import Dict, Set

from monk_ir.ir.attr import Type
from monk_ir.ir.body import BLOCK, Block, Body
from monk_ir.ir.globals import EXPORTED, INTERNAL
from monk_ir.ir.module import Func, SymbolTable, attrs_trimmed
from monk_ir.ir.names import is_name
from monk_ir.registry.errors import rust_debug
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import FuncContext, OpContext, SigPlace
from monk_ir.verify.cfg import Cfg
from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.ops import (
    ARG,
    PARAM,
    RESULT,
    Scope,
    Site,
    Sites,
    check_inner,
    check_op,
)


def all_blocks(body: Body) -> List[Block]:
    """Every block of a function, at any depth, in the spec's order
    (`Func.allBlocks`): each block, then the blocks of its ops' regions."""
    var out = List[Block]()
    for p in body.parts():
        if p.kind == BLOCK:
            out.append(body.block_at(p.region, p.block))
    return out^


def check(
    f: Func,
    mut ocx: OpContext,
    fcx: FuncContext,
    locs: Set[UInt32],
    reg: Registry,
    mut out: List[Diagnostic],
):
    """Checks the function `f` of a table whose symbols `fcx` and `ocx`
    hold, against the location references `locs`."""
    if f.body.kind:
        out.append(
            Diagnostic.at_func(
                f.name,
                String(
                    "the function's body is a region of kind ",
                    f.body.kind.value(),
                    ": a function's body is a region of the core's kind",
                ),
            )
        )
    ref blocks = f.body.blocks
    if len(blocks) == 0:
        out.append(
            Diagnostic.at_func(f.name, "the function has no entry block")
        )
    elif len(blocks[0].params) > 0:
        out.append(
            Diagnostic.at_block(
                f.name,
                blocks[0],
                String(
                    "the entry block ^",
                    blocks[0].label,
                    (
                        " declares arguments: its arguments are the function's"
                        " parameters"
                    ),
                ),
            )
        )
    var all = all_blocks(f.body)
    var types = Dict[String, Type]()
    for d in f.params:
        check_def(f, d.name, d.ty, types, reg, out)
    for b in all:
        for d in b.params:
            check_def(f, d.name, d.ty, types, reg, out)
        for o in b.ops:
            for d in o.results:
                check_def(f, d.name, d.ty, types, reg, out)
    for t in f.results:
        check_type(f, reg, t, "a result type of the function", out)
    for b in all:
        if not is_name(b.label):
            out.append(
                Diagnostic.at_block(
                    f.name,
                    b,
                    String(
                        "label ",
                        rust_debug(b.label),
                        " is not one or more name characters",
                    ),
                )
            )
    var labels = Set[String]()
    var cfg = Cfg(f)
    for b in blocks:
        if b.label in labels:
            out.append(
                Diagnostic.at_block(
                    f.name,
                    b,
                    String("label ^", b.label, " names more than one block"),
                )
            )
        labels.add(b.label)
        if not cfg.reachable(b.label):
            out.append(
                Diagnostic.at_block(
                    f.name,
                    b,
                    String(
                        "block ^", b.label, " is not reachable from the entry"
                    ),
                )
            )
        if len(b.ops) == 0:
            out.append(
                Diagnostic.at_block(
                    f.name, b, String("block ^", b.label, " holds no ops")
                )
            )
    var by_label = Dict[String, Int]()
    for i in range(len(blocks)):
        if blocks[i].label not in by_label:
            by_label[blocks[i].label] = i
    var scope = Scope(cfg^, by_label^, types^, sites(f))
    ocx.func = f.name
    ocx.results = f.results.copy()
    for b in blocks:
        for i in range(len(b.ops)):
            check_op(scope, f, ocx, fcx, locs, reg, b, i, out)
    for owner in all:
        for o in owner.ops:
            for r in o.regions:
                for inner in f.body.inner[r].blocks:
                    for i in range(len(inner.ops)):
                        check_inner(
                            scope, f, ocx, fcx, locs, reg, inner, i, out
                        )
    for rule in reg.func_rules:
        try:
            rule.check(fcx, f)
        except why:
            if len(blocks) > 0:
                out.append(Diagnostic.at_block(f.name, blocks[0], String(why)))
            else:
                out.append(Diagnostic.at_func(f.name, String(why)))
    check_signature(f, reg, ocx.symbols, out)


def check_def(
    f: Func,
    name: String,
    ty: Type,
    mut types: Dict[String, Type],
    reg: Registry,
    mut out: List[Diagnostic],
):
    """Checks one definition of a value: defined once, named by a name, of
    a valid type."""
    if name in types:
        out.append(
            Diagnostic.at_func(
                f.name, String("value %", name, " is defined more than once")
            )
        )
    else:
        types[name] = ty.copy()
    if not is_name(name):
        out.append(
            Diagnostic.at_func(
                f.name,
                String(
                    "value name ",
                    rust_debug(name),
                    " is not one or more name characters",
                ),
            )
        )
    check_type(f, reg, ty, String("the type of %", name), out)


def check_signature(
    f: Func, reg: Registry, symbols: SymbolTable, mut out: List[Diagnostic]
):
    """The rules of a function's signature (`Func.SigValid`): its
    parameters do not end in `...`, it holds their attributes and its
    results' as the text reads them, and the dialect of each parameter's or
    result's type allows its attributes, given the layouts of its table
    `symbols`."""
    if f.linkage != INTERNAL and f.linkage != EXPORTED:
        out.append(Diagnostic.at_func(f.name, "unknown function linkage"))
    if f.variadic:
        out.append(
            Diagnostic.at_func(
                f.name,
                (
                    "the function's parameters end in ...: a koan function is"
                    " not variadic, only an external declaration is"
                ),
            )
        )
    if not attrs_trimmed(f.param_attrs, len(f.params)) or not attrs_trimmed(
        f.result_attrs, len(f.results)
    ):
        out.append(
            Diagnostic.at_func(
                f.name,
                (
                    "the function holds the attributes of its parameters or"
                    " results in another form than the text reads"
                ),
            )
        )
    for i in range(len(f.params)):
        if not reg.sig_attrs(
            f.params[i].ty, f.param_attrs_of(i), SigPlace.param(), symbols
        ):
            out.append(
                Diagnostic.at_func(
                    f.name,
                    String(
                        "the attributes of parameter %",
                        f.params[i].name,
                        " are not ones its type allows",
                    ),
                )
            )
    for i in range(len(f.results)):
        if not reg.sig_attrs(
            f.results[i],
            f.result_attrs_of(i),
            SigPlace.of_result(len(f.results)),
            symbols,
        ):
            out.append(
                Diagnostic.at_func(
                    f.name,
                    (
                        "the attributes of a result of the function are not"
                        " ones its type allows"
                    ),
                )
            )


def check_type(
    f: Func, reg: Registry, t: Type, what: String, mut out: List[Diagnostic]
):
    """Checks a stated type, which `what` names."""
    match reg.check_type(t):
        case .valid():
            pass
        case .invalid(why):
            out.append(
                Diagnostic.at_func(
                    f.name, String(what, ", ", t, ", is not valid: ", why)
                )
            )
        case .malformed(why):
            out.append(
                Diagnostic.at_func(
                    f.name, String(what, ", ", t, ", does not decode: ", why)
                )
            )


def sites(f: Func) -> Sites:
    """The definition sites of each value among the top-level blocks."""
    var out = Sites()
    for d in f.params:
        out.add(d.name, Site(PARAM, String(), 0))
    for b in f.body.blocks:
        for d in b.params:
            out.add(d.name, Site(ARG, b.label, 0))
        for j in range(len(b.ops)):
            for d in b.ops[j].results:
                out.add(d.name, Site(RESULT, b.label, j))
    return out^
