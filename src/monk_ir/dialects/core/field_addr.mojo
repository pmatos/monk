"""The field address: `fieldaddr` (`decodeFieldAddr` in
`lean/Koan/Core/FieldAddrText.lean`, `fieldAddrValue` and `elemAddrValue` in
`lean/Koan/Core/FieldAddr.lean`, `Op.Valid` in
`lean/Koan/Core/Validation.lean`; pmatos/funk#236): the port of funk's
`dialects/core/field_addr.rs`.

`fieldaddr` has two attributes, the symbol of an aggregate's layout and the
number of one of its fields, counted from 0, as in
`%q: ptr = fieldaddr @pair 1 %p`. It takes a pointer of `ptr<N>`, and an
integer of any width after it, the index of an element of a repeated field,
as in `%e: ptr = fieldaddr @row 0 %p, %k`, and defines a pointer of the same
memory: the pointer moved by the field's offset, plus the index, read as
signed, times the units from one element to the next. Validation requires
that the symbol name a layout of the op's table in the memory of its
pointer, that the field be one of the layout's, and that only a repeated
field take an index. It is pure: it is never UB, and its result is poison
only for a poison operand.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import INT_KIND, PTR_KIND, core_type, parse_u32
from monk_ir.effects import Effects
from monk_ir.ir.attr import INT, SYM
from monk_ir.ir.int import Integer
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes
from monk_ir.text.chars import print_symbol


def attrs(op: OpTypes) raises -> Tuple[String, Integer]:
    """The layout's symbol and the field's number: the two attributes, the
    number not negative."""
    if (
        len(op.attrs) == 2
        and op.attrs[0].kind() == SYM
        and op.attrs[1].kind() == INT
    ):
        var i = Integer(op.attrs[1].text())
        if not i.is_negative():
            return (op.attrs[0].text(), i^)
    raise Error(
        String(
            "fieldaddr takes two attributes, a layout's symbol and a field's",
            " number, such as @pair 1",
        )
    )


def shape(op: OpTypes) -> Optional[Tuple[UInt32, Bool]]:
    """The memory of the pointer that `fieldaddr` takes, and whether it takes
    an index too, when its operands and result decode."""
    var indexed: Bool
    if len(op.operands) == 1:
        indexed = False
    elif len(op.operands) == 2:
        var k = core_type(op.operands[1])
        if not k or k.value().kind != INT_KIND:
            return None
        indexed = True
    else:
        return None
    var p = core_type(op.operands[0])
    if not p or p.value().kind != PTR_KIND or len(op.results) != 1:
        return None
    var r = core_type(op.results[0])
    if r and r.value() == p.value():
        return (p.value().a, indexed)
    return None


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%q: ptr = fieldaddr @pair 1 %p` and
    `%e: ptr = fieldaddr @row 0 %p, %k`."""
    _ = attrs(op)
    if shape(op):
        return OpShape()
    raise Error(
        String(
            "fieldaddr takes a pointer, and an integer index, and defines a",
            " pointer of the same memory, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """The layout is one of the table's, of the pointer's memory, and has
    the field, which is repeated when the op takes an index."""
    var si = attrs(op)
    ref s = si[0]
    ref i = si[1]
    var nk = shape(op)
    if not nk:
        raise Error("fieldaddr does not decode")
    var n = nk.value()[0]
    var indexed = nk.value()[1]
    var sym = print_symbol(s)
    var a = cx.symbols.layout(s)
    if not a:
        raise Error(String("fieldaddr ", sym, " names no aggregate's layout"))
    ref layout = a.value()
    if layout.memory != UInt64(n):
        raise Error(
            String(
                "fieldaddr ",
                sym,
                " is a layout of memory ",
                layout.memory,
                ", but its pointer is of memory ",
                n,
            )
        )
    var k = parse_u32(i.text)
    if not k or Int(k.value()) >= len(layout.fields):
        raise Error(
            String(
                "fieldaddr ",
                sym,
                " ",
                i.text,
                " names no field: ",
                sym,
                " has ",
                len(layout.fields),
                " fields",
            )
        )
    if indexed and not layout.fields[Int(k.value())].count:
        raise Error(
            String(
                "fieldaddr ",
                sym,
                " ",
                i.text,
                " takes an index, but the field is not repeated",
            )
        )


def effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def fieldaddr() -> OpSpec:
    """`fieldaddr`: pure."""
    return OpSpec("fieldaddr", decode, effects).with_check(check)
