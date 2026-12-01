"""The function that a `call` names: the part of funk's `lower/call.rs`
that the frame reads, in a file of its own so that `frame` does not import
the lowering context that holds a frame.
"""

from monk_ir.ir.attr import SYM
from monk_ir.ir.body import Op


def callee(op: Op) -> Optional[String]:
    """The function that `op` calls, if it is a `call`."""
    if op.name == "call" and len(op.attrs) == 1 and op.attrs[0].kind() == SYM:
        return op.attrs[0].text()
    return None
