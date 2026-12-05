"""The field address `fieldaddr` (`dialects/core/field_addr.mojo` in
`monk_ir`; `docs/decisions/x86-64-backend-lowering-memory.md#field-addresses`).

`fieldaddr @s i %p` adds the offset of the field `i` of the layout `@s`
to the address, and `fieldaddr @s i %p, %k` adds `k` times the field's
stride too: the units of one value of its type rounded up to its
alignment, as `Field.place` in `lean/Koan/Execution/RunItems.lean` gives
it. The layout is the first of the module's own table with that symbol,
the one validation checked the op against. Its memory is the pointer's,
which the backend realises with 8-bit units, or the pointer is already
reported where it is defined, so the units are bytes.

The index is read as signed, as `ptradd`'s offset is, and an `i128`
index takes its low half. The address wraps at 64 bits where the spec's
offset does not; the two agree on every access the spec allows. The
field's type is not a value of the op, so a field of a type that the
backend does not lower, such as `i24`, still has its address computed.

`Places`, which the lowering context holds, lives in `places.mojo`.
"""

from monk_ir.ir.attr import INT, SYM
from monk_ir.ir.body import Op
from monk_ir.text.chars import print_symbol

from monk_x86_64.asm import Reg
from monk_x86_64.lower.provenance import derive
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.lower.memory import load_signed


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is `fieldaddr`."""
    if name == "fieldaddr":
        return field_addr
    return None


def index(text: String) -> Optional[Int]:
    """The field's number that `text` spells, if it is one that a list
    can hold."""
    var b = text.as_bytes()
    if len(b) == 0 or len(b) > 18:
        return None
    var v = 0
    for c in b:
        if c < 48 or c > 57:
            return None
        v = v * 10 + Int(c - 48)
    return v


def place(cx: Cx, op: Op) raises Unlowered -> Tuple[UInt64, Int32]:
    """The offset of the field that `op` names, and its stride."""
    if (
        len(op.attrs) != 2
        or op.attrs[0].kind() != SYM
        or op.attrs[1].kind() != INT
    ):
        raise Unlowered.why(
            "fieldaddr takes a layout's symbol and a field's number"
        )
    var s = op.attrs[0].text()
    var i = op.attrs[1].text()
    var fs = cx.places[].fields.get(s)
    var n = index(i)
    if fs and n and n.value() < len(fs.value()):
        var field = fs.value()[n.value()]
        if field:
            return field.value()
    raise Unlowered.why(
        String(
            "fieldaddr ",
            print_symbol(s),
            " ",
            i,
            " names no field that can be placed",
        )
    )


def field_addr(mut cx: Cx, op: Op) raises Unlowered:
    """`%q: ptr<N> = fieldaddr @s i %p` and
    `%q: ptr<N> = fieldaddr @s i %p, %k`."""
    if len(op.operands) == 0 or len(op.results) != 1:
        raise Unlowered.why(
            "fieldaddr takes a pointer and an index and defines a pointer"
        )
    ref q = op.results[0]
    var p = op.operands[0]
    _ = cx.width(q.name)
    _ = cx.width(p)
    var placed = place(cx, op)
    var offset = placed[0]
    var stride = placed[1]
    cx.load(Reg.Rax, p)
    if len(op.operands) == 2:
        load_signed(cx, op.operands[1])
        if stride != 1:
            cx.asm.ins("imulq", String("$", stride, ", %rcx, %rcx"))
        cx.asm.ins("addq", "%rcx, %rax")
    elif len(op.operands) > 2:
        raise Unlowered.why("fieldaddr takes at most one index")
    # The offset is added modulo 2^64, where the address wraps, through
    # `%rcx` when it does not fit a displacement.
    var low = UInt64(1) << 31
    var high = UInt64.max - low
    if offset == 0:
        pass
    elif offset < low:
        cx.asm.ins("leaq", String(Int(offset), "(%rax), %rax"))
    elif offset > high:
        cx.asm.ins(
            "leaq", String(-Int(UInt64.max - offset) - 1, "(%rax), %rax")
        )
    else:
        cx.asm.ins("movabsq", String("$", offset, ", %rcx"))
        cx.asm.ins("addq", "%rcx, %rax")
    cx.store(q.name, Reg.Rax)
    if cx.provenance:
        derive(cx, op, offset, UInt64(stride))
