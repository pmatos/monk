"""Width changes: `zext`, `sext` and `trunc` (`decodeCast` in
`lean/Koan/Core/Text.lean`, `Op.Valid` in `lean/Koan/Core/Validation.lean`):
the port of funk's `dialects/core/width.rs`.

Each op takes one `iM` and defines one `iN`, with no attributes. Any `M`
and `N` decode, so a text whose op changes to the same width, or in the
wrong direction, parses. Validation then rejects it: `zext` and `sext`
strictly widen, with `M < N`, and `trunc` strictly narrows, with `N < M`
(ADR-2026-10-29-2006).
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import int_width
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def width_changes() -> List[String]:
    """The width changes, each as the text names it."""
    return ["zext", "sext", "trunc"]


def cast_widths(op: OpTypes) -> Optional[Tuple[UInt32, UInt32]]:
    """The widths `M` and `N` of an op that takes one `iM` and defines one
    `iN`."""
    if len(op.operands) != 1 or len(op.results) != 1:
        return None
    var m = int_width(op.operands[0])
    var n = int_width(op.results[0])
    if not m or not n:
        return None
    return (m.value(), n.value())


def widens(name: String) -> Bool:
    """Whether the op widens, as `zext` and `sext` do, rather than narrows."""
    return name != "trunc"


def decode(name: String, op: OpTypes) raises -> OpShape:
    """`%w: iN = zext %x`, and `sext` and `trunc` likewise."""
    if len(op.attrs) > 0:
        raise Error(String(name, " takes no attributes"))
    if cast_widths(op):
        return OpShape()
    raise Error(
        String(
            name,
            " takes one operand of an integer type and defines one value of an",
            " integer type, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def check(name: String, cx: OpContext, op: OpTypes) raises:
    """`zext` and `sext` strictly widen and `trunc` strictly narrows."""
    guard case .Some(w) = cast_widths(op) else:
        return
    var m = w[0]
    var n = w[1]
    var valid: Bool
    var rule: String
    if widens(name):
        valid = m < n
        rule = "strictly widens, from iM to iN with M < N"
    else:
        valid = n < m
        rule = "strictly narrows, from iM to iN with N < M"
    if valid:
        return
    raise Error(String(name, " ", rule, ", not from i", m, " to i", n))


def effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def cast(var name: String) -> OpSpec:
    """The op `name`: `zext`, `sext` or `trunc`."""
    return OpSpec(name^, decode, effects).with_check(check)
