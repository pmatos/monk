"""Pointer and memory ops of generated valid modules (#97): `alloca`,
`ptradd`, `fieldaddr`, `load`, `store`, `memcpy`, `memmove` and `memset`,
on the memories that the module's data layout declares and with its
aggregates' layouts (`memories.mojo`).

Each op is one that validation accepts (`Op.Valid` in
`lean/Koan/Core/Validation.lean`): the accesses are `nonatomic`, `volatile`
or not, with an alignment that is a power of two no larger than `LIMIT` or
none; an allocation is on the stack, of an integer, pointer or float type
of the module's memories, of a count of at least 1; a copy or a move
takes two pointers of one memory; a `memset` writes values as wide as its
memory's unit; and a `fieldaddr` names an aggregate's layout in the memory
of its pointer and one of its fields, with an index of any width when the
field is repeated. A pointer is one in scope, of the memory the op needs,
or a new allocation; the integers are values in scope or new ones, of any
width. A load gives an integer of any width or a pointer of any memory, and
a store writes either.

Nothing runs these modules, so an access may be out of bounds, misaligned
or read fresh memory, and a `memcpy` may copy a range onto itself: that is
UB or poison, not invalid. The pointers stay apart from the integer values
in `Body`, and no signature or block argument takes one.
"""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.dialects.core.types import memory as memory_of
from monk_ir.generate.body import Body
from monk_ir.generate.define import value
from monk_ir.generate.draw import Widths, pick, width
from monk_ir.generate.memories import memories, scalar
from monk_ir.generate.rng import Rng
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Op
from monk_ir.ir.layout import memory as entry


def type_attr(ty: Type) -> Attr:
    """The attribute that spells the type `ty`, as `alloca` carries it."""
    if ty.args:
        return Attr.app(ty.name, ty.args.value())
    return Attr.word(ty.name)


def align_attr(mut rng: Rng) -> Attr:
    """`align(A)`, of a power of two no larger than `LIMIT`."""
    return Attr.app("align", [Attr.int(Int128(1) << Int128(rng.below(24)))])


def any_int(mut rng: Rng, mut body: Body) -> String:
    """An integer value of any width: one in scope, or a new one."""
    return value(rng, body, int_type(width(rng, Widths.ANY)))


def allocate(mut rng: Rng, mut body: Body, n: UInt32) -> String:
    """A new `alloca` in memory `n`, of a type of the module's memories, a
    count that is often 1, and an alignment or none."""
    var element = scalar(rng, memories(body.layout))
    var op = (
        Op("alloca", body.loc(rng))
        .attr(Attr.word("stack"))
        .attr(type_attr(element))
    )
    if rng.one_in(3):
        var counts: List[Int128] = [2, 3, 8, Int128(1) << 62]
        op = op^.attr(Attr.int(counts[pick(rng, len(counts))]))
    if rng.one_in(3):
        op = op^.attr(align_attr(rng))
    return body.pointer_of(rng, op^, ptr_type(n))


def any_memory(mut rng: Rng, body: Body) -> UInt32:
    """One of the module's memories."""
    var mems = memories(body.layout)
    return mems[pick(rng, len(mems))]


def pointer(mut rng: Rng, mut body: Body, n: Optional[UInt32]) -> String:
    """A pointer of memory `n`, or of any memory when `n` is `None`: often
    one in scope, otherwise a new allocation."""
    var have = List[String]()
    for p in body.pointers:
        if not n or memory_of(p.ty).value() == n.value():
            have.append(p.name)
    if len(have) > 0 and not rng.one_in(4):
        return have[pick(rng, len(have))]
    var m = n.value() if n else any_memory(rng, body)
    return allocate(rng, body, m)


def pointer_memory(body: Body, p: String) -> UInt32:
    """The memory of the pointer `p` in scope."""
    for d in body.pointers:
        if d.name == p:
            return memory_of(d.ty).value()
    return 0


def access(mut rng: Rng, var op: Op) -> Op:
    """`op` with the attributes of a valid `load` or `store`: `nonatomic`,
    `volatile` one time in six, and `align(A)` one time in three."""
    op = op^.attr(Attr.word("nonatomic"))
    if rng.one_in(6):
        op = op^.attr(Attr.word("volatile"))
    if rng.one_in(3):
        op = op^.attr(align_attr(rng))
    return op^


def field_address(mut rng: Rng, mut body: Body, agg: Aggregate):
    """`fieldaddr` of one of the fields of `agg`, through a pointer of its
    memory, with an index when the field is repeated."""
    var i = pick(rng, len(agg.fields))
    var p = pointer(rng, body, UInt32(agg.memory))
    var op = (
        Op("fieldaddr", body.loc(rng))
        .attr(Attr.sym(agg.name))
        .attr(Attr.int(Int128(i)))
        .operand(p)
    )
    if agg.fields[i].count:
        op = op^.operand(any_int(rng, body))
    _ = body.pointer_of(rng, op^, ptr_type(UInt32(agg.memory)))


def offset(mut rng: Rng, mut body: Body):
    """`ptradd` of a pointer and an integer of any width."""
    var p = pointer(rng, body, None)
    var k = any_int(rng, body)
    var op = Op("ptradd", body.loc(rng)).operand(p).operand(k)
    _ = body.pointer_of(rng, op^, ptr_type(pointer_memory(body, p)))


def load(mut rng: Rng, mut body: Body):
    """`load` of an integer of any width, or one time in five of a pointer
    of any memory."""
    var p = pointer(rng, body, None)
    var op = access(rng, Op("load", body.loc(rng))).operand(p)
    if rng.one_in(5):
        _ = body.pointer_of(rng, op^, ptr_type(any_memory(rng, body)))
    else:
        _ = body.result_of(rng, op^, int_type(width(rng, Widths.ANY)))


def store(mut rng: Rng, mut body: Body):
    """`store` of an integer of any width, or one time in five of a pointer
    in scope."""
    var v: String
    if len(body.pointers) > 0 and rng.one_in(5):
        v = body.pointers[pick(rng, len(body.pointers))].name
    else:
        v = any_int(rng, body)
    var p = pointer(rng, body, None)
    body.ops.append(
        access(rng, Op("store", body.loc(rng))).operand(v).operand(p)
    )


def copy(mut rng: Rng, mut body: Body, name: String):
    """`memcpy` or `memmove`, `name`, between two pointers of one memory,
    which may be the same pointer, of a length of any width."""
    var d = pointer(rng, body, None)
    var s = pointer(rng, body, pointer_memory(body, d))
    var n = any_int(rng, body)
    body.ops.append(
        Op(name, body.loc(rng))
        .attr(Attr.word("nonatomic"))
        .operand(d)
        .operand(s)
        .operand(n)
    )


def fill(mut rng: Rng, mut body: Body):
    """`memset` of a value as wide as its memory's unit, of a length of any
    width."""
    var d = pointer(rng, body, None)
    var unit = entry(body.layout, pointer_memory(body, d)).value().unit
    var v = value(rng, body, int_type(unit))
    var n = any_int(rng, body)
    body.ops.append(
        Op("memset", body.loc(rng))
        .attr(Attr.word("nonatomic"))
        .operand(d)
        .operand(v)
        .operand(n)
    )


def memory_op(mut rng: Rng, mut body: Body):
    """Adds one pointer or memory op to the block, with the ops that define
    its operands before it."""
    var k = rng.below(8)
    if k == 2:
        var with_fields = List[Int]()
        for i in range(len(body.aggregates)):
            if len(body.aggregates[i].fields) > 0:
                with_fields.append(i)
        if len(with_fields) > 0:
            var i = with_fields[pick(rng, len(with_fields))]
            field_address(rng, body, body.aggregates[i].copy())
            return
        k = 1
    if k == 0:
        _ = allocate(rng, body, any_memory(rng, body))
    elif k == 1:
        offset(rng, body)
    elif k == 3:
        load(rng, body)
    elif k == 4:
        store(rng, body)
    elif k == 5:
        copy(rng, body, "memcpy")
    elif k == 6:
        copy(rng, body, "memmove")
    else:
        fill(rng, body)
