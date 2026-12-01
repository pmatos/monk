"""The canonical text of a module, written piece by piece to a sink that may
fail: the streaming half of funk's `text/print.rs`, its `write_module`.

The canonical text of nested regions grows with the square of their depth,
so it can be far larger than the text it comes from
(`docs/decisions/rust-ir-and-tools.md#nesting`). `write_module` never
holds it whole: it writes each piece, an op's head, a block's label or a
location, to the sink as soon as it is printed, and stops at the sink's
first failure. The pieces themselves come from the printer, so the text is
the one that `print_module` gives.
"""

from monk_ir.ir.body import BLOCK, ROOT, Body, Part
from monk_ir.ir.location import write_location
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol
from monk_ir.text.printer import (
    Frame,
    ItemsFrame,
    child,
    child_count,
    enter,
    indent,
    leave,
    write_aggregate,
    write_dialect_item,
    write_dialects,
    write_extern,
    write_global,
    write_layout,
    write_signature,
)


trait Sink:
    """Where a canonical text goes, piece by piece. Each piece is whole
    characters."""

    def put(mut self, piece: StringSpan) -> Bool:
        """Takes `piece`. Returns False when the sink failed, after which
        the writer stops."""
        ...


def flush_piece[S: Sink](mut out: S, mut piece: String) -> Bool:
    """Passes `piece` to `out` and empties it. Returns False when the sink
    failed."""
    if piece.byte_length() == 0:
        return True
    var ok = out.put(piece)
    piece = String()
    return ok


def stream_part[S: Sink](mut out: S, body: Body, root: Part, n0: Int) -> Bool:
    """A block or an op at indentation `n0`, with the blocks and ops of its
    regions at any depth, a piece at each step of the walk."""
    var piece = String()
    var n = n0
    enter(piece, body, root, n)
    if not flush_piece(out, piece):
        return False
    var path: List[Frame] = [Frame(root, 0)]
    while len(path) > 0:
        var top = path[len(path) - 1]
        if top.next < child_count(body, top.part):
            var c = child(body, top.part, top.next)
            path[len(path) - 1].next += 1
            enter(piece, body, c, n)
            path.append(Frame(c, 0))
        else:
            _ = path.pop()
            leave(piece, body, top.part, n)
        if not flush_piece(out, piece):
            return False
    return True


def stream_func[S: Sink](mut out: S, f: Func, n: Int) -> Bool:
    """A function at indentation `n`, with its line feed."""
    var piece = String()
    write_signature(
        piece,
        "func",
        f.name,
        f.params,
        f.param_attrs,
        f.variadic,
        f.results,
        f.result_attrs,
        n,
    )
    piece += " {\n"
    if not flush_piece(out, piece):
        return False
    for b in range(len(f.body.blocks)):
        if not stream_part(out, f.body, Part(BLOCK, ROOT, b, 0), n):
            return False
    indent(piece, n)
    piece += "}\n"
    return flush_piece(out, piece)


def stream_items[S: Sink](mut out: S, m: Module) -> Bool:
    """The items of the module and of its nested modules, each followed by
    an empty line, as `write_items` prints them, one item at a time."""
    var piece = String()
    var open: List[ItemsFrame] = [ItemsFrame(-1, 0, 0)]
    while len(open) > 0:
        var top = open[len(open) - 1]
        ref items = m.items_of(top.table)
        if top.next >= len(items):
            _ = open.pop()
            if len(open) > 0:
                indent(piece, open[len(open) - 1].n)
                piece += "}\n\n"
                if not flush_piece(out, piece):
                    return False
            continue
        open[len(open) - 1].next += 1
        var n = top.n
        match items[top.next]:
            case .func(f):
                if not stream_func(out, f, n):
                    return False
                piece += "\n"
            case .dialect(i):
                write_dialect_item(piece, i, n)
                piece += "\n"
            case .aggregate(a):
                write_aggregate(piece, a, n)
                piece += "\n"
            case .global_(g):
                write_global(piece, g, n)
                piece += "\n"
            case .extern_(e):
                write_extern(piece, e, n)
                piece += "\n"
            case .module(i):
                ref nm = m.nested[i]
                indent(piece, n)
                piece.write("module ", print_symbol(nm.name), "() {\n")
                write_dialects(piece, nm.dialects, n + 2)
                open.append(ItemsFrame(i, 0, n + 2))
        if not flush_piece(out, piece):
            return False
    return True


def write_module[S: Sink](mut out: S, m: Module) -> Bool:
    """Writes the canonical text of `m` to `out`, piece by piece. Returns
    False, having stopped, at the sink's first failure."""
    var piece = String()
    write_dialects(piece, m.dialects, 0)
    write_layout(piece, m.layout)
    if not flush_piece(out, piece):
        return False
    if not stream_items(out, m):
        return False
    piece += "locs {\n"
    for e in m.locs.entries:
        piece.write("  ", e.key, " = ")
        write_location(piece, e.loc)
        piece += "\n"
        if not flush_piece(out, piece):
            return False
    piece += "}\n"
    return flush_piece(out, piece)
