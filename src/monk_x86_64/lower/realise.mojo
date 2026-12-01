"""The memories that the backend realises: the part of funk's
`lower/memory.rs` that the driver reads for every pointer value, in a file
of its own so that the lowering context imports it without importing the
memory family's lowerings, which import the context.
"""

from monk_ir.ir.layout import MemLayout, memory, order_word, LITTLE

from monk_x86_64.width import POINTER


def realised(layout: List[MemLayout], n: UInt32) raises -> MemLayout:
    """The entry of memory `n` in `layout` when the backend realises it:
    8-bit units and 64-bit pointers, in little-endian order; or raises why
    not."""
    var found = memory(layout, n)
    if not found:
        raise Error(String("the data layout declares no memory ", n))
    var e = found.value().copy()
    if e.unit == 8 and e.pointer == POINTER and e.order == LITTLE:
        return e^
    raise Error(
        String(
            "the x86-64 backend realises a memory of 8-bit units and 64-bit",
            " little-endian pointers, not memory ",
            n,
            " of ",
            e.unit,
            "-bit units and ",
            e.pointer,
            "-bit ",
            order_word(e.order),
            " pointers",
        )
    )
