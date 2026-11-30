"""The alignment that `alloca`, `load` and `store` write: `align(A)`, last
among their attributes and written only when the op gives an alignment
(`decodeAlign` in `lean/Koan/Core/AllocaText.lean`), and its rule in
validation, the data layout's rule for its own alignments
(`MemLayout.ValidAlign` in the Lean). The port of funk's
`dialects/core/align.rs`.
"""

from monk_ir.dialects.core.types import parse_u32
from monk_ir.ir.attr import Attr
from monk_ir.ir.int import Integer
from monk_ir.ir.layout import LIMIT, valid_align


def decode_align(rest: List[Attr]) -> Optional[Optional[Integer]]:
    """Reads the attributes after an op's others: none, or `align(A)` with
    `A` not negative. An empty inner value when there are none, `None`
    when they do not decode."""
    if len(rest) == 0:
        return Optional[Integer](None)
    if (
        len(rest) != 1
        or not rest[0].is_app("align")
        or rest[0].arg_count() != 1
    ):
        return None
    var a = rest[0].arg(0).as_integer()
    if not a or a.value().is_negative():
        return None
    return Optional[Integer](a.value().copy())


def check_align(op: String, a: String) raises:
    """Checks the alignment `a` that the op `op` writes, in decimal with no
    sign, against the data layout's rule for its own alignments
    (`valid_align`)."""
    var n = parse_u32(a)
    if n and valid_align(n.value()):
        return
    if n and (n.value() == 0 or n.value() & (n.value() - 1) != 0):
        raise Error(String(op, " aligns to a power of two of units, not ", a))
    raise Error(
        String(
            op,
            " aligns to at most ",
            LIMIT,
            " units, as the data layout does, not ",
            a,
        )
    )
