"""Division and remainder: `sdiv`, `udiv`, `srem` and `urem` (`Op.decode`
and `decodeExact` in `lean/Koan/Core/Text.lean`): the port of funk's
`dialects/core/div.rs`.

Each op takes two `iN` and defines one `iN`. `sdiv` and `udiv` have one
flag, `exact`, written at most once; `srem` and `urem` have no attributes.
So `sdiv exact exact`, `udiv nsw` and `srem exact` do not decode. A broken
`exact` gives poison and a zero divisor is immediate UB, at run time, so
validation has no rule for these ops beyond their signature (`Op.Valid`
in `lean/Koan/Core/Validation.lean`).
"""

from monk_ir.dialects.core.arith import bin_width
from monk_ir.dialects.core.common import type_list
from monk_ir.effects import Effects
from monk_ir.ir.attr import WORD, Attr
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def division_ops() -> List[Tuple[String, Bool]]:
    """The division and remainder ops, each with whether it may have the flag
    `exact`."""
    return [
        (String("sdiv"), True),
        (String("udiv"), True),
        (String("srem"), False),
        (String("urem"), False),
    ]


def may_be_exact(name: String) -> Bool:
    """Whether the op `name` may have the flag `exact`, as
    `division_ops` says."""
    for entry in division_ops():
        if entry[0] == name:
            return entry[1]
    return False


def decode_flags(op: String, exact: Bool, attrs: List[Attr]) raises:
    """Checks that the attributes of the op `op` are none, or `exact` alone
    when `exact` is one of its flags (`decodeExact`), or raises why not."""
    if not exact and len(attrs) > 0:
        raise Error(String(op, " takes no attributes"))
    for a in attrs:
        if a.is_word("exact"):
            continue
        if a.kind() == WORD:
            raise Error(String(op, "'s flag is exact, not ", a.text()))
        raise Error(String(op, "'s attributes are its flag exact, not ", a))
    if len(attrs) > 1:
        raise Error(String(op, " has the flag exact more than once"))


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%q: iN = sdiv %a, %b`, and `udiv`, `srem` and `urem` likewise."""
    decode_flags(name, may_be_exact(name), op.attrs)
    if bin_width(op.operands, op.results):
        return OpShape()
    raise Error(
        String(
            name,
            " takes two operands of one integer type and defines one value of",
            " that type, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def effects(name: String, op: OpTypes) -> Effects:
    """May-UB, on a zero or poison divisor, and for `sdiv` and `srem` on
    the signed minimum by `-1`. `exact` gives poison when it is broken,
    so with it the op may produce poison too (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.may_ub = True
    e.may_poison = may_be_exact(name) and len(op.attrs) > 0
    return e^


def division(var name: String) -> OpSpec:
    """The op `name`: `sdiv`, `udiv`, `srem` or `urem`."""
    return OpSpec(name^, decode, effects)


def sdiv() -> OpSpec:
    """`sdiv`, which may have the flag `exact`."""
    return division("sdiv")


def udiv() -> OpSpec:
    """`udiv`, which may have the flag `exact`."""
    return division("udiv")


def srem() -> OpSpec:
    """`srem`, which has no attributes."""
    return division("srem")


def urem() -> OpSpec:
    """`urem`, which has no attributes."""
    return division("urem")
