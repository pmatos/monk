"""How many generated well-formed modules hold each shape that the round
trip must cover and validation rejects, and how many are rejected: the
`Shapes` and `shapes` of funk's `crates/funk-ir/tests/wellformed.rs`."""

from std.collections import Dict

from monk_ir.dialects.core.types import float_format
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.modules import Dialects, module, toy_dialect
from monk_ir.generate.wellformed.shaper import TOY_OP, WELL_FORMED_MODULES
from monk_ir.ir.attr import APP, STR, SYM, Attr
from monk_ir.ir.body import Op
from monk_ir.ir.location import LocTable, location_refs
from monk_ir.ir.module import Func, Item, Module
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.registry.registry import Registry
from monk_ir.verify.module import verify
from generated import all_ops, blocks, funcs
import wellformed_externs


def registry() raises -> Registry:
    """The core dialect and the toy dialect of the generator."""
    var reg = core_registry()
    reg.register(toy_dialect())
    return reg^


def generated(dialects: Dialects) -> List[Module]:
    """The modules of the seeds from 0."""
    var out = List[Module]()
    for seed in range(Int(WELL_FORMED_MODULES)):
        var rng = Rng(UInt64(seed))
        out.append(module(rng, dialects))
    return out^


def has_unreachable_block(f: Func) -> Bool:
    """Whether some top-level block of `f` is not reached from its entry by
    the successors of the top-level blocks' ops."""
    ref bs = f.body.blocks
    var seen = List[Bool](length=len(bs), fill=False)
    var stack: List[Int] = [0]
    while len(stack) > 0:
        var k = stack.pop()
        if len(bs) == 0 or seen[k]:
            continue
        seen[k] = True
        for op in bs[k].ops:
            for s in op.succs:
                for i in range(len(bs)):
                    if bs[i].label == s.label:
                        stack.append(i)
                        break
    return False in seen


def table_is_valid(t: LocTable) -> Bool:
    """Whether the table is valid (`LocTable.Valid`): references in
    increasing order, each location built from entries before it, ranges
    well formed and fused locations of two or more references."""
    var keys = List[UInt32]()
    for e in t.entries:
        keys.append(e.key.value)
    for i in range(1, len(keys)):
        if keys[i - 1] >= keys[i]:
            return False
    for e in t.entries:
        var ok = True
        match e.loc:
            case .range(r):
                var l1 = r.start_line
                var l2 = r.end_line
                var c1 = r.start_col
                var c2 = r.end_col
                ok = l1 >= 1 and (
                    l1 < l2 or (l1 == l2 and (c1 == 0 or c2 == 0 or c1 <= c2))
                )
            case .fused(refs):
                ok = len(refs) >= 2
            case _:
                pass
        if not ok:
            return False
        for x in location_refs(e.loc):
            if not (x < e.key) or x.value not in keys:
                return False
    return True


def first_sym(op: Op) -> Optional[String]:
    """The symbol of the op's first attribute, if it is one."""
    if len(op.attrs) > 0 and op.attrs[0].kind() == SYM:
        return op.attrs[0].text()
    return None


def nested_has(m: Module, name: String) -> Bool:
    """Whether a module nested in `m`, as its own item, has a function with
    an op named `name`, at any depth."""
    for item in m.items:
        match item:
            case .module(i):
                for f in funcs_of(m.nested[i].items):
                    for op in all_ops(f):
                        if op.name == name:
                            return True
            case _:
                pass
    return False


def funcs_of(items: List[Item]) -> List[Func]:
    """The functions of `items`."""
    var out = List[Func]()
    for item in items:
        match item:
            case .func(f):
                out.append(f.copy())
            case _:
                pass
    return out^


def attr_kinds(op: Op) -> Tuple[Bool, Bool, Bool]:
    """Whether the attributes of `op` hold a string, an applied attribute
    with arguments and one without. The applied attributes of the core's
    own ops are left out: a `call_indirect`'s signature, its first
    attribute `params(...)` and its second `results(...)`, the `align(A)` of
    an `alloca`, a `load` or a `store`, and the pointer type `ptr(N)` that an
    `alloca` allocates, its second attribute (#97); any other attribute of
    them counts."""
    var strings = False
    var applied = False
    var applied_to_none = False
    for i in range(len(op.attrs)):
        ref a = op.attrs[i]
        if op.name == "call_indirect" and (
            (i == 0 and a.is_app("params")) or (i == 1 and a.is_app("results"))
        ):
            continue
        if op.name in ["alloca", "load", "store"] and a.is_app("align"):
            continue
        if op.name == "alloca" and i == 1 and a.is_app("ptr"):
            continue
        for node in a.nodes:
            strings = strings or node.kind == STR
            applied = applied or (node.kind == APP and node.args > 0)
            applied_to_none = applied_to_none or (
                node.kind == APP and node.args == 0
            )
    return (strings, applied, applied_to_none)


def has(mut n: Dict[String, Int], key: String, yes: Bool):
    """Counts `yes` under `key`."""
    n[key] = n.get(key, 0) + Int(yes)


def shapes(dialects: Dialects) raises -> Dict[String, Int]:
    """How many modules hold each shape, by the name of funk's field of
    `Shapes`."""
    var reg = registry()
    var n = Dict[String, Int]()
    for m in generated(dialects):
        var fs = funcs(m)
        var symbols = List[String]()
        for f in fs:
            symbols.append(f.name)
        var keys = List[UInt32]()
        for e in m.locs.entries:
            keys.append(e.key.value)
        var all = List[Op]()
        var core_regions = False
        var toy_regions = False
        var kinded = False
        var nested_regions = False
        var in_regions = False
        for f in fs:
            var top = 0
            for b in f.body.blocks:
                for op in b.ops:
                    top += Int(op.name == "fieldaddr")
            var deep = 0
            for op in all_ops(f):
                deep += Int(op.name == "fieldaddr")
                if len(op.regions) > 0:
                    core_regions = core_regions or op.name != TOY_OP
                    toy_regions = toy_regions or op.name == TOY_OP
                    for r in op.regions:
                        ref region = f.body.inner[r]
                        kinded = kinded or Bool(region.kind)
                        for b in region.blocks:
                            for o in b.ops:
                                nested_regions = (
                                    nested_regions or len(o.regions) > 0
                                )
                all.append(op.copy())
            in_regions = in_regions or deep > top
        has(n, "core_regions", core_regions)
        has(n, "toy_regions", toy_regions)
        has(n, "kinded_regions", kinded)
        has(n, "nested_regions", nested_regions)
        var strings = False
        var applied = False
        var applied_to_none = False
        for op in all:
            var k = attr_kinds(op)
            strings = strings or k[0]
            applied = applied or k[1]
            applied_to_none = applied_to_none or k[2]
        has(n, "strings", strings)
        has(n, "applied", applied)
        has(n, "applied_to_none", applied_to_none)
        var fused_none = False
        var fused_one = False
        for e in m.locs.entries:
            match e.loc:
                case .fused(r):
                    fused_none = fused_none or len(r) == 0
                    fused_one = fused_one or len(r) == 1
                case _:
                    pass
        has(n, "fused_none", fused_none)
        has(n, "fused_one", fused_one)
        var unreachable = False
        var labels = False
        var args = False
        for f in fs:
            unreachable = unreachable or has_unreachable_block(f)
            var bs = blocks(f)
            var defined = List[String]()
            for d in f.params:
                defined.append(d.name)
            for b in bs:
                for d in b.params:
                    defined.append(d.name)
            for b in bs:
                for op in b.ops:
                    for d in op.results:
                        defined.append(d.name)
            for b in bs:
                for op in b.ops:
                    for s in op.succs:
                        var known = False
                        for c in bs:
                            known = known or c.label == s.label
                        labels = labels or not known
                        for a in s.args:
                            args = args or a not in defined
        has(n, "unreachable", unreachable)
        has(n, "undefined_labels", labels)
        has(n, "undefined_args", args)
        var callees = False
        var missing = False
        for op in all:
            if (
                op.name == "call"
                and len(op.attrs) == 1
                and op.attrs[0].kind() == SYM
            ):
                callees = callees or op.attrs[0].text() not in symbols
            missing = missing or op.loc.value not in keys
        has(n, "undefined_callees", callees)
        has(n, "broken_tables", not table_is_valid(m.locs))
        has(n, "missing_locs", missing)
        var nested_modules = False
        var modules_in_modules = False
        var nested_externs = False
        var dialect_items = False
        var globals = List[String]()
        var layouts = List[String]()
        var float_fields = False
        var externs = False
        var extern_names = List[String]()
        for item in m.items:
            match item:
                case .module(i):
                    nested_modules = True
                    for x in m.nested[i].items:
                        match x:
                            case .module(_):
                                modules_in_modules = True
                            case .extern_(_):
                                nested_externs = True
                            case _:
                                pass
                case .dialect(_):
                    dialect_items = True
                case .aggregate(a):
                    layouts.append(a.name)
                    for t in a.types():
                        float_fields = float_fields or Bool(float_format(t))
                case .global_(g):
                    globals.append(g.name)
                case .extern_(e):
                    externs = True
                    extern_names.append(e.name)
                case _:
                    pass
        has(n, "nested_modules", nested_modules)
        has(n, "modules_in_modules", modules_in_modules)
        has(n, "dialect_items", dialect_items)
        has(n, "aggregates", len(layouts) > 0)
        has(n, "float_fields", float_fields)
        var field_addrs = False
        var indexed = False
        var chained = False
        var of_layouts = False
        var made = List[String]()
        for op in all:
            if op.name == "fieldaddr":
                for d in op.results:
                    made.append(d.name)
        var global_addrs = False
        var of_globals = False
        var of_funcs = False
        var of_externs = False
        var through_externs = False
        # A declaration's address, of a symbol that names no function, and
        # a call through it, matched within one function.
        for f in fs:
            var ops = all_ops(f)
            var addrs = List[String]()
            for op in ops:
                var sym = first_sym(op)
                if (
                    op.name == "funcaddr"
                    and Bool(sym)
                    and sym.value() in extern_names
                    and sym.value() not in symbols
                ):
                    of_externs = True
                    for d in op.results:
                        addrs.append(d.name)
            for op in ops:
                if op.name == "call_indirect" and op.operands[0] in addrs:
                    through_externs = True
        for op in all:
            var sym = first_sym(op)
            if op.name == "fieldaddr":
                field_addrs = True
                indexed = indexed or len(op.operands) == 2
                chained = chained or op.operands[0] in made
                of_layouts = of_layouts or (
                    Bool(sym) and sym.value() in layouts
                )
            elif op.name == "globaladdr":
                global_addrs = True
                of_globals = of_globals or (
                    Bool(sym) and sym.value() in globals
                )
            elif op.name == "funcaddr":
                of_funcs = of_funcs or (Bool(sym) and sym.value() in symbols)
        has(n, "field_addrs", field_addrs)
        has(n, "indexed_field_addrs", indexed)
        has(n, "field_addrs_of_layouts", of_layouts)
        has(n, "chained_field_addrs", chained)
        has(n, "field_addrs_in_regions", in_regions)
        has(n, "nested_field_addrs", nested_has(m, "fieldaddr"))
        has(n, "globals", len(globals) > 0)
        has(n, "global_addrs", global_addrs)
        has(n, "global_addrs_of_globals", of_globals)
        has(n, "nested_global_addrs", nested_has(m, "globaladdr"))
        has(n, "func_addrs_of_funcs", of_funcs)
        has(n, "nested_func_addrs", nested_has(m, "funcaddr"))
        has(n, "func_addrs_of_externs", of_externs)
        has(n, "calls_through_externs", through_externs)
        has(n, "externs", externs)
        has(n, "nested_externs", nested_externs)
        var diagnostics = verify(m, reg)
        wellformed_externs.count(m, diagnostics, n)
        has(n, "rejected", len(diagnostics) > 0)
    return n^


def show(n: Dict[String, Int]) -> String:
    """The counts, as `name: count` lines."""
    var out = String()
    for e in n.items():
        out += String(e.key, ": ", e.value, "\n")
    return out^
