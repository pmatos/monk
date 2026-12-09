"""The cells of the proper tail calls `tail_call` and `tail_call_indirect`
(#54, ADR-2026-11-09-1553).

Each is one cell, whatever its callee and operands, as a call's callee is
not part of its cell: what a tail call passes is what its callee takes,
whose `func` row counts it, and it gives no result of its own. Both sides
have them since the x86-64 backend lowers them: the defined runs of
`tail-call.koan` fill the differential cells, and its UB runs and the
fixed form's empty result fill the interpreter-only ones.
"""

from cell_types import Cell, CellError, Row, Table
from koantext import Op

TAIL_CALL = "tail_call"
TAIL_CALL_INDIRECT = "tail_call_indirect"
TAIL_OPS = (TAIL_CALL, TAIL_CALL_INDIRECT)
TAIL_CALLS = "tail_calls"


def tail_cell(op: Op) -> Cell:
    """The cell of a tail call. It binds nothing, so one that defines a
    value is not a cell."""
    if op.results:
        raise CellError(f"{op.name} defines a value, so it is not a cell")
    return Cell(TAIL_CALLS, op.name, "", "")


def tail_table() -> Table:
    """The table of the two cells of the tail calls."""
    return Table(
        TAIL_CALLS,
        ("",),
        tuple(Row(op, "", (Cell(TAIL_CALLS, op, "", ""),)) for op in TAIL_OPS),
    )
