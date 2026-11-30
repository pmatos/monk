"""What the ops that give an item's address share, `globaladdr` (#237) and
`funcaddr` (#235): one attribute, the item's symbol, no operands and one
pointer result, of any memory (`decodeGlobalAddr` and `decodeFuncAddr`). The
port of funk's `dialects/core/symbol_addr.rs`.
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import PTR_KIND, core_type
from monk_ir.ir.attr import SYM
from monk_ir.registry.spec import OpTypes


def decode(
    name: String, item: String, op: OpTypes
) raises -> Tuple[String, UInt32]:
    """The symbol and the memory of the pointer result of the op `name`,
    whose one attribute is `item`, such as "a global's symbol, such as
    @msg"."""
    if len(op.attrs) != 1 or op.attrs[0].kind() != SYM:
        raise Error(String(name, " takes one attribute, ", item))
    if len(op.operands) == 0 and len(op.results) == 1:
        var r = core_type(op.results[0])
        if r and r.value().kind == PTR_KIND:
            return (op.attrs[0].text(), r.value().a)
    raise Error(not_a_pointer(name, op))


def not_a_pointer(name: String, op: OpTypes) -> String:
    """The message of the op `name` used at a shape other than no operands
    and one pointer result."""
    return String(
        name,
        " takes no operands and defines a pointer, not ",
        type_list(op.operands),
        " -> ",
        type_list(op.results),
    )
