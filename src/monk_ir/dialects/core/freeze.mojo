"""Poison control: `freeze` (`Op.decode` in `lean/Koan/Core/Text.lean`):
the port of funk's `dialects/core/freeze.rs`.

`freeze` takes one `iN` and defines one `iN` of the same width, with no
attributes. It gives its operand unchanged when that is not poison, and
otherwise an arbitrary value chosen once, so every use of its result sees
the same bits (ADR-2026-10-29-2006, ADR-2026-10-29-2017).
"""

from monk_ir.dialects.core.common import type_list
from monk_ir.dialects.core.types import int_width
from monk_ir.effects import Effects
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def decode_freeze(name: String, op: OpTypes) raises -> OpShape:
    """`%f: iN = freeze %x`."""
    if len(op.attrs) > 0:
        raise Error("freeze takes no attributes")
    var same_width = False
    if len(op.operands) == 1 and len(op.results) == 1:
        var w = int_width(op.operands[0])
        var r = int_width(op.results[0])
        same_width = Bool(w) and Bool(r) and r.value() == w.value()
    if same_width:
        return OpShape()
    raise Error(
        String(
            "freeze takes one operand of an integer type and defines one",
            " value of that type, not ",
            type_list(op.operands),
            " -> ",
            type_list(op.results),
        )
    )


def freeze_effects(name: String, op: OpTypes) -> Effects:
    """Pure (`Core.Op.effects`)."""
    return Effects.pure()


def freeze() -> OpSpec:
    """`freeze`: pure."""
    return OpSpec("freeze", decode_freeze, freeze_effects)
