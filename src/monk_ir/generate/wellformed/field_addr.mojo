"""Field addresses that the text writes and reads back, whether or not
validation accepts them (pmatos/funk#236): `fieldaddr` of a layout of the module or of
a symbol that names none, a field of any number, a pointer of any memory,
and an index of any width or none, in blocks at any depth, of the module's
functions and of its nested modules'. The port of funk's
`generate/wellformed/field_addr.rs`.

Each pointer comes from an `alloca` of its memory, or from an earlier
`fieldaddr`, so its type is known wherever the op stands. Pointers are kept
apart from the function's other values, which the generator also passes to
integer ops.
"""

from monk_ir.dialects.core.types import MAX_MEMORY, int_width
from monk_ir.generate.draw import Widths, pick, symbol, width
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.shaper import PointerDef, Shaper, insert
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import ROOT, Block, Body, Op
from monk_ir.ir.module import Func


def any_block(mut rng: Rng, body: Body, region: Int) -> Tuple[Int, Int]:
    """A block of the region `region` of `body`, which must have one: one
    of its blocks, or in one draw of two a block of a region of one of that
    block's ops, at any depth. It is given as its region and its index
    there."""
    var b = pick(rng, body.region_len(region))
    var block = body.block_at(region, b)
    var owners = List[Int]()
    for k in range(len(block.ops)):
        for r in block.ops[k].regions:
            if len(body.inner[r].blocks) > 0:
                owners.append(k)
                break
    if len(owners) == 0 or rng.one_in(2):
        return (region, b)
    ref op = block.ops[owners[pick(rng, len(owners))]]
    var regions = List[Int]()
    for r in op.regions:
        if len(body.inner[r].blocks) > 0:
            regions.append(r)
    return any_block(rng, body, regions[pick(rng, len(regions))])


def place(mut rng: Rng, mut body: Body, var op: Op):
    """Inserts `op` anywhere in a block of `body` at any depth; `body`
    must have a block."""
    var at = any_block(rng, body, ROOT)
    if at[0] == ROOT:
        insert(rng, body.blocks[at[1]].ops, op^)
    else:
        insert(rng, body.inner[at[0]].blocks[at[1]].ops, op^)


def add_field_addrs(
    mut s: Shaper, mut rng: Rng, mut f: Func, layouts: List[String]
):
    """Adds one to three `fieldaddr` ops to blocks of `f` at any depth,
    with the `alloca` that defines each new pointer and the `const` of each
    new index; `f` must have a block."""
    for _ in range(Int(1 + rng.below(3))):
        var ops = List[Op]()
        var p = pointer(s, rng, ops)
        var op = field_addr(s, rng, p, layouts, ops)
        ops.append(op^)
        for o in ops:
            place(rng, f.body, o.copy())


def pointer(mut s: Shaper, mut rng: Rng, mut ops: List[Op]) -> PointerDef:
    """A pointer the function defines, and its memory: an earlier one, or a
    new one that an `alloca` pushed on `ops` defines."""
    if len(s.pointers) > 0 and rng.one_in(2):
        return s.pointers[pick(rng, len(s.pointers))].copy()
    var k = rng.below(4)
    var n: UInt32
    if k <= 1:
        n = 0
    elif k == 2:
        n = 1 + UInt32(rng.below(3))
    else:
        n = MAX_MEMORY
    var op = (
        Op("alloca", s.loc(rng)).attr(Attr.word("stack")).attr(Attr.word("i8"))
    )
    var d = s.define_pointer(rng, n)
    var name = d.name
    op.results.append(d^)
    ops.append(op^)
    return PointerDef(name^, n)


def field_addr(
    mut s: Shaper,
    mut rng: Rng,
    p: PointerDef,
    layouts: List[String],
    mut ops: List[Op],
) -> Op:
    """`fieldaddr` of `p`: of a layout from `layouts` three times in four
    when there is one, else of any symbol, often a function's; of a field of
    any number; and with an index in one draw of two. A new index is a
    `const` pushed on `ops`."""
    var layout: String
    if len(layouts) > 0 and not rng.one_in(4):
        layout = layouts[pick(rng, len(layouts))]
    elif len(s.symbols) > 0 and rng.one_in(2):
        layout = s.symbols[pick(rng, len(s.symbols))]
    else:
        layout = symbol(rng)
    var k = rng.below(6)
    var field: Int128
    if k == 0:
        field = Int128(UInt64.max)
    elif k == 1:
        field = Int128(1) << 64
    else:
        field = Int128(rng.below(4))
    var op = (
        Op("fieldaddr", s.loc(rng))
        .attr(Attr.sym(layout^))
        .attr(Attr.int(field))
        .operand(p.name)
    )
    if rng.one_in(2):
        op = op^.operand(index(s, rng, ops))
    op.results.append(s.define_pointer(rng, p.memory))
    return op^


def index(mut s: Shaper, mut rng: Rng, mut ops: List[Op]) -> String:
    """An integer the function defines, or a new `const` pushed on
    `ops`."""
    var ints = List[String]()
    for v in s.values:
        if int_width(v.ty):
            ints.append(v.name)
    if len(ints) > 0 and not rng.one_in(3):
        return ints[pick(rng, len(ints))]
    var w = width(rng, Widths.ANY)
    var op = s.constant_op(rng, w)
    var name = op.results[0].name
    ops.append(op^)
    return name^
