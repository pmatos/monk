"""The cells of aggregates passed by value, the markers `byval` and `sret`
(#53, ADR-2026-11-09-1550).

A marker is a cell for each place that gives it a run of its own: a
`byval` parameter, whose callee gets a fresh copy of the caller's memory,
and an `sret` result, whose caller gets fresh memory that the callee's
`ret` fills, of a function of the module; and the same markers on an
external declaration that a `call` names, where the world sees the copy
and fills the memory. A function's cells count when a test reaches it, as
its ops' cells do (`coverage.reachable`). They are not cells of an op, so
`coverage.exercised` reads them from the signatures.

The differential side has the places of the module's own functions, since
the x86-64 backend lowers them (#53's stage 6); calls to a scripted world
stay on the interpreter-only side until the native world builder takes
aggregates.
"""

from cell_types import Cell, Row, Table
from koantext import Function, Header, Op

BY_VALUE = "by_value"
MARKERS = ("byval", "sret")
PARAMETER = "a parameter"
RESULT = "a result"
EXTERNAL = "an external call"
PLACES = (PARAMETER, RESULT, EXTERNAL)


def marked(attrs: tuple[tuple[str, ...], ...], word: str) -> bool:
    """Whether a place of `attrs` carries the marker `word`."""
    return any(a.startswith(word + "(") for place in attrs for a in place)


def cell(marker: str, place: str) -> Cell:
    return Cell(BY_VALUE, marker, place, "")


def signature_cells(
    params: tuple[tuple[str, ...], ...],
    results: tuple[tuple[str, ...], ...],
    byval_place: str,
    sret_place: str,
) -> set[Cell]:
    found = set()
    if marked(params, "byval"):
        found.add(cell("byval", byval_place))
    if marked(results, "sret"):
        found.add(cell("sret", sret_place))
    return found


def function_cells(f: Function) -> set[Cell]:
    """The cells of the markers in the signature of the function `f`."""
    return signature_cells(f.param_attrs, f.result_attrs, PARAMETER, RESULT)


def call_cells(op: Op, declarations: dict[str, Header]) -> set[Cell]:
    """The cells of a `call` of an external declaration with markers."""
    if op.name != "call" or not op.attrs or op.attrs[0] not in declarations:
        return set()
    d = declarations[op.attrs[0]]
    return signature_cells(d.param_attrs, d.result_attrs, EXTERNAL, EXTERNAL)


def by_value_table(places: tuple[str, ...]) -> Table:
    """The table of the markers at `places`, one cell each."""
    return Table(
        BY_VALUE,
        ("",),
        tuple(
            Row(marker, place, (cell(marker, place),))
            for marker in MARKERS
            for place in places
            if (marker, place) != ("byval", RESULT)
            and (marker, place) != ("sret", PARAMETER)
        ),
    )
