"""The canonical printer (`lean/Koan/Text/Print.lean`): the port of funk's
`text/print.rs`. It is the formatter: `monk fmt` prints a module with it,
and it writes every value name, attribute and location as stored,
renumbering nothing (P3).

The layout: single spaces between tokens, a space after each comma and after
the colon of a definition; blocks at the indentation of their function or
op, their ops two spaces deeper; one op per line, ending with its location
reference; a nested module's body two spaces deeper than its `module` line;
one empty line after each item; then the location table; and a line feed at
the end of every line.

Regions and nested modules nest to any depth, so they are printed from the
steps of a walk that keeps its path on the heap, not by recursive calls.
"""

from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Attr, Type, write_commas
from monk_ir.ir.body import BLOCK, OP, REGION, ROOT, Body, Def, Op, Part
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.globals import EXPORTED, Global, InitPiece
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.location import LocTable, write_location
from monk_ir.ir.module import DialectItem, Func, Item, Module
from monk_ir.text.chars import print_symbol, quote


def indent(mut out: String, n: Int):
    """Writes `n` spaces."""
    for _ in range(n):
        out += " "


@fieldwise_init
struct Frame(Copyable, ImplicitlyCopyable, Movable):
    """A part on the path of a walk, and the index of its next child."""

    var part: Part
    var next: Int


def child_count(body: Body, p: Part) -> Int:
    """The number of children of `p`: a region's blocks, a block's ops or an
    op's regions."""
    if p.kind == REGION:
        return body.region_len(p.region)
    if p.kind == BLOCK:
        return body.ops_len(p.region, p.block)
    return len(body.op_regions(p))


def child(body: Body, p: Part, i: Int) -> Part:
    """The child at `i` of `p`."""
    if p.kind == REGION:
        return Part(BLOCK, p.region, i, 0)
    if p.kind == BLOCK:
        return Part(OP, p.region, p.block, i)
    return Part(REGION, body.op_regions(p)[i], 0, 0)


def write_part(mut out: String, body: Body, root: Part, n0: Int):
    """A block or an op at indentation `n0`, with the blocks and ops of its
    regions at any depth: each region's blocks two spaces deeper than its
    op, and each block's ops two spaces deeper than the block."""
    var n = n0
    enter(out, body, root, n)
    var path: List[Frame] = [Frame(root, 0)]
    while len(path) > 0:
        var top = path[len(path) - 1]
        if top.next < child_count(body, top.part):
            var c = child(body, top.part, top.next)
            path[len(path) - 1].next += 1
            enter(out, body, c, n)
            path.append(Frame(c, 0))
        else:
            _ = path.pop()
            leave(out, body, top.part, n)


def enter(mut out: String, body: Body, p: Part, mut n: Int):
    """What the walk writes when it reaches `p`."""
    if p.kind == OP:
        write_op_head(out, n, body.op_at(p))
    elif p.kind == REGION:
        out += " {"
        var kind = body.region_kind(p.region)
        if kind:
            out += " "
            out += kind.value()
        out += "\n"
        n += 2
    else:
        write_block_head(out, n, body, p)
        n += 2


def leave(mut out: String, body: Body, p: Part, mut n: Int):
    """What the walk writes when it leaves `p`."""
    if p.kind == OP:
        out.write(" ", body.op_at(p).loc, "\n")
    elif p.kind == REGION:
        n -= 2
        indent(out, n)
        out += "}"
    else:
        n -= 2


def write_op_head(mut out: String, n: Int, op: Op):
    """An op up to its regions, at indentation `n`."""
    indent(out, n)
    if len(op.results) > 0:
        write_commas(out, op.results)
        out += " = "
    out += op.name
    for a in op.attrs:
        out.write(" ", a)
    var sep = " "
    for x in op.operands:
        out.write(sep, "%", x)
        sep = ", "
    for s in op.succs:
        out.write(sep, s)
        sep = ", "


def write_block_head(mut out: String, n: Int, body: Body, p: Part):
    """A block's label and arguments, at indentation `n`."""
    indent(out, n)
    var b = body.block_at(p.region, p.block)
    out.write("^", b.label)
    if len(b.params) > 0:
        out += "("
        write_commas(out, b.params)
        out += ")"
    out += ":\n"


def write_attrs(mut out: String, attrs: List[Attr]):
    """Attributes, each after a space (`printAttrs`)."""
    for a in attrs:
        out.write(" ", a)


def write_signature(
    mut out: String,
    kind: StringSpan,
    name: StringSpan,
    params: List[Def],
    param_attrs: List[List[Attr]],
    variadic: Bool,
    results: List[Type],
    result_attrs: List[List[Attr]],
    n: Int,
):
    """A function's header at indentation `n`, of kind `kind`, up to its
    `{` (`Func.printParams`, `Func.printResults`)."""
    indent(out, n)
    out.write(kind, " ", print_symbol(name), "(")
    for i in range(len(params)):
        if i > 0:
            out += ", "
        out.write(params[i])
        if i < len(param_attrs):
            write_attrs(out, param_attrs[i])
    if variadic:
        out += "..." if len(params) == 0 else ", ..."
    out += ")"
    for i in range(len(results)):
        out += " -> " if i == 0 else ", "
        out.write(results[i])
        if i < len(result_attrs):
            write_attrs(out, result_attrs[i])


def write_func_header(mut out: String, f: Func, n: Int):
    """The function's signature, with its linkage before the symbol."""
    write_signature(
        out,
        "func export" if f.linkage == EXPORTED else "func",
        f.name,
        f.params,
        f.param_attrs,
        f.variadic,
        f.results,
        f.result_attrs,
        n,
    )


def write_func(mut out: String, f: Func, n: Int):
    """A function at indentation `n`: an item of kind `func`
    (`Func.print`). Its header, labels and `}` are at `n`, its ops two
    spaces deeper."""
    write_func_header(out, f, n)
    out += " {\n"
    for b in range(len(f.body.blocks)):
        write_part(out, f.body, Part(BLOCK, ROOT, b, 0), n)
    indent(out, n)
    out += "}\n"


def write_extern(mut out: String, e: Extern, n: Int):
    """An external declaration at indentation `n`, with its line feed
    (`Extern.print`)."""
    write_signature(
        out,
        "extern nocallback" if e.nocallback else "extern",
        e.name,
        e.params,
        e.param_attrs,
        e.variadic,
        e.results,
        e.result_attrs,
        n,
    )
    out += " {\n"
    indent(out, n)
    out += "}\n"


def write_header(
    mut out: String,
    kind: StringSpan,
    name: StringSpan,
    params: List[Def],
    results: List[Type],
    n: Int,
):
    """The header of an item at indentation `n`, as the one production of
    an item writes it."""
    indent(out, n)
    out.write(kind, " ", print_symbol(name), "(")
    write_commas(out, params)
    out += ")"
    if len(results) > 0:
        out += " -> "
        write_commas(out, results)


def write_dialect_item(mut out: String, i: DialectItem, n: Int):
    """An item of a dialect's kind at indentation `n`, with its line feed
    (`DialectItem.print`)."""
    write_header(out, i.kind, i.name, i.params, i.results, n)
    write_attrs(out, i.attrs)
    out += " {\n"
    indent(out, n)
    out += "}\n"


def write_aggregate(mut out: String, a: Aggregate, n: Int):
    """An aggregate's layout at indentation `n`, with its line feed
    (ADR-2026-11-16-1546)."""
    write_header(out, "aggregate", a.name, List[Def](), List[Type](), n)
    out.write(" memory(", a.memory, ") size(", a.size, ") align(", a.align, ")")
    for f in a.fields:
        out.write(" field(", f.offset, ", ", f.ty)
        if f.count:
            out.write(", ", f.count.value())
        out += ")"
    out += " {\n"
    indent(out, n)
    out += "}\n"


def write_global(mut out: String, g: Global, n: Int):
    """A global at indentation `n`, with its line feed (`Global.attrs`,
    ADR-2026-11-09-1546)."""
    write_header(out, "global", g.name, List[Def](), List[Type](), n)
    if g.memory != 0:
        out.write(" memory(", g.memory, ")")
    out.write(" size(", g.size, ") align(", g.align, ")")
    if g.constant:
        out += " const"
    if g.linkage == EXPORTED:
        out += " export"
    for p in g.init:
        match p:
            case .units(us):
                out += " units("
                write_commas(out, us)
                out += ")"
            case .zeros(k):
                out.write(" zeros(", k, ")")
            case .addr(a):
                if a.offset == 0:
                    out.write(" addr(", print_symbol(a.sym), ")")
                else:
                    out.write(
                        " addr(", print_symbol(a.sym), ", ", a.offset, ")"
                    )
    out += " {\n"
    indent(out, n)
    out += "}\n"


def write_dialects(mut out: String, names: List[String], n: Int):
    """A dialect set at indentation `n`, then an empty line, or nothing
    when it names no dialect."""
    if len(names) == 0:
        return
    indent(out, n)
    out += "dialects "
    write_commas(out, names)
    out += "\n\n"


def write_target(mut out: String, target: Optional[String], n: Int):
    if target:
        indent(out, n)
        out.write("target ", quote(target.value()), "\n\n")


def write_layout(mut out: String, layout: List[MemLayout]):
    """A data layout, then an empty line, or nothing when it is empty."""
    if len(layout) == 0:
        return
    out += "layout "
    write_commas(out, layout)
    out += "\n\n"


@fieldwise_init
struct ItemsFrame(Copyable, ImplicitlyCopyable, Movable):
    """A list of items being written: its table, the next item and the
    indentation."""

    var table: Int
    var next: Int
    var n: Int


def write_items(mut out: String, m: Module, table: Int, n0: Int):
    """The items of the symbol table `table` at indentation `n0`, each
    followed by an empty line. A nested module's body is two spaces deeper
    than its `module` line, and its `}` at that line's indentation
    (ADR-2026-11-10-1510). The lists of items that enclose the one being
    written wait on a stack."""
    var open: List[ItemsFrame] = [ItemsFrame(table, 0, n0)]
    while len(open) > 0:
        var top = open[len(open) - 1]
        ref items = m.items_of(top.table)
        if top.next >= len(items):
            _ = open.pop()
            if len(open) > 0:
                indent(out, open[len(open) - 1].n)
                out += "}\n\n"
            continue
        open[len(open) - 1].next += 1
        var n = top.n
        match items[top.next]:
            case .func(f):
                write_func(out, f, n)
                out += "\n"
            case .dialect(i):
                write_dialect_item(out, i, n)
                out += "\n"
            case .aggregate(a):
                write_aggregate(out, a, n)
                out += "\n"
            case .global_(g):
                write_global(out, g, n)
                out += "\n"
            case .extern_(e):
                write_extern(out, e, n)
                out += "\n"
            case .module(i):
                ref nm = m.nested[i]
                indent(out, n)
                out.write("module ", print_symbol(nm.name), "() {\n")
                write_dialects(out, nm.dialects, n + 2)
                write_target(out, nm.target, n + 2)
                open.append(ItemsFrame(i, 0, n + 2))


def write_locs(mut out: String, t: LocTable):
    """The location table."""
    out += "locs {\n"
    for e in t.entries:
        out.write("  ", e.key, " = ")
        write_location(out, e.loc)
        out += "\n"
    out += "}\n"


def print_module(m: Module) -> String:
    """The canonical text of a module (`Module.print`)."""
    var out = String()
    write_dialects(out, m.dialects, 0)
    write_target(out, m.target, 0)
    write_layout(out, m.layout)
    write_items(out, m, -1, 0)
    write_locs(out, m.locs)
    return out^


def print_op(body: Body, p: Part, n: Int) -> String:
    """The canonical text of the op at `p` of `body`, at indentation `n`,
    with its line feed."""
    var out = String()
    write_part(out, body, p, n)
    return out^


def print_func(f: Func) -> String:
    """The canonical text of one function, with its line feed."""
    var out = String()
    write_func(out, f, 0)
    return out^
