"""The cell of inline assembly `asm` (#52, ADR-2026-11-03-0557).

`asm` is one cell, whatever its target, template, constraints, clobbers,
effects, operands and results, as a call's callee is not part of its cell.
Only the interpreter-only side has it: the backend rejects `asm` until the
C frontend brings constraint handling (#52, ADR-2026-11-09-1552).
"""

from cell_types import Cell, CellError, Row, Table
from koantext import Op

ASM = "asm"
ASSEMBLY = "assembly"


def asm_cell(op: Op) -> Cell:
    """The cell of an `asm`: one. Its text gives three strings, its target,
    template and constraints, then its clobbers and its effects; any other
    text of it does not decode, so it is not a cell."""
    strings = all(a.startswith('"') and a.endswith('"') for a in op.attrs[:3])
    if (
        len(op.attrs) == 5
        and strings
        and op.attrs[3].startswith("clobbers(")
        and op.attrs[4].startswith("effects(")
    ):
        return Cell(ASSEMBLY, ASM, "", "")
    raise CellError(f"asm {' '.join(op.attrs)} is not a cell")


def asm_table() -> Table:
    """The table of the one cell of `asm`."""
    return Table(ASSEMBLY, ("",), (Row(ASM, "", (Cell(ASSEMBLY, ASM, "", ""),)),))
