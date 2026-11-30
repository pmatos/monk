"""What the core's op families share: the port of the helpers of funk's
`dialects/core/mod.rs`.
"""

from monk_ir.ir.attr import Type, write_commas


def type_list(tys: List[Type]) -> String:
    """Writes a list of types as `(t1, t2)`, for messages."""
    var out = String("(")
    write_commas(out, tys)
    out += ")"
    return out^
