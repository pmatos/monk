"""Integer arithmetic: `add`, `sub` and `mul` with their flags (`Op.decode`
and `decodeWrap` in `lean/Koan/Core/Text.lean`): the port of funk's
`dialects/core/arith.rs`.

Each op takes two `iN` and defines one `iN`. Its attributes are its flags,
`nuw` and `nsw`: none, one, or both, and then `nuw` before `nsw`. Each flag
has one spelling and is written at most once, so `add nsw nuw`, `add nuw nuw`
and `add exact` do not decode. A broken flag gives poison, not an error, so
validation has no rule for these ops beyond their signature (`Op.Valid` in
`lean/Koan/Core/Validation.lean`).
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import int_width
from monk_ir.effects import Effects
from monk_ir.ir.attr import WORD, Attr, Type
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def wrap_flag_sets() -> List[List[String]]:
    """The flags that `add`, `sub` and `mul` may have, each set as the text
    writes it (`decodeWrap`): none, `nuw`, `nsw`, or both with `nuw`
    first."""
    return [List[String](), ["nuw"], ["nsw"], ["nuw", "nsw"]]


def bin_width(operands: List[Type], results: List[Type]) -> Optional[UInt32]:
    """The width `N` of an op that takes two `iN` and defines one `iN`
    (`binWidth`)."""
    if len(operands) != 2 or len(results) != 1:
        return None
    var w = int_width(operands[0])
    var b = int_width(operands[1])
    var r = int_width(results[0])
    if not w or not b or not r:
        return None
    if b.value() != w.value() or r.value() != w.value():
        return None
    return w


def decode_flags(op: String, attrs: List[Attr]) raises:
    """Checks that the attributes of the op `op` are one of the wrap flag
    sets, or raises why they are not."""
    var words = List[String]()
    for a in attrs:
        if a.kind() != WORD:
            raise Error(
                String(op, "'s attributes are its flags nuw and nsw, not ", a)
            )
        var w = a.text()
        if w != "nuw" and w != "nsw":
            raise Error(String(op, "'s flags are nuw and nsw, not ", w))
        words.append(w)
    for ok in wrap_flag_sets():
        if words == ok:
            return
    for w in words:
        if words.count(w) > 1:
            raise Error(String(op, " has the flag ", w, " more than once"))
    raise Error(String(op, " writes its flags in one order, nuw before nsw"))


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%r: iN = add %a, %b`, and `sub` and `mul` likewise, each with the
    flags `nuw` and `nsw`."""
    decode_flags(name, op.attrs)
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
    """Pure without flags. A flag gives poison when it is broken, so with one
    the op may produce poison (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.may_poison = len(op.attrs) > 0
    return e^


def wrap(var name: String) -> OpSpec:
    """The op `name`: `add`, `sub` or `mul`."""
    return OpSpec(name^, decode, effects)
