"""The location table (`LocTable.Valid` in
`lean/Koan/Validation/LocTable.lean`). The port of funk's
`verify/locs.rs`.

Each entry has a distinct reference, in increasing order, so one table has
one spelling. A location built from others refers only to entries before
it. A fused location fuses at least two. A source range starts at line 1
or later and does not end before it starts. Every reference, line and
column is below `2^32`: the IR holds them as `UInt32`, so no table can
break that rule.
"""

from std.collections import Set

from monk_ir.ir.location import (
    LocTable,
    Location,
    location_refs,
    write_location,
)


def check(t: LocTable, keys: Set[UInt32]) -> List[String]:
    """The broken rules of the table, whose references are `keys`."""
    var out = List[String]()
    for i in range(1, len(t.entries)):
        var a = t.entries[i - 1].key
        var b = t.entries[i].key
        if not (a < b):
            out.append(
                String(
                    "location table: ",
                    b,
                    " comes after ",
                    a,
                    ": references are unique and in increasing order",
                )
            )
    for e in t.entries:
        var why = malformed(e.loc)
        if why:
            var s = String("location table: ", e.key, " = ")
            write_location(s, e.loc)
            s += String(": ", why.value())
            out.append(s^)
        for x in location_refs(e.loc):
            if x.value not in keys:
                out.append(
                    String(
                        "location table: ",
                        e.key,
                        " refers to ",
                        x,
                        ", which the table does not hold",
                    )
                )
            elif not (x < e.key):
                out.append(
                    String(
                        "location table: ",
                        e.key,
                        " refers to ",
                        x,
                        ", which does not come before it",
                    )
                )
    return out^


def malformed(loc: Location) -> Optional[String]:
    """Why a location is not well formed (`Location.WellFormed`)."""
    match loc:
        case .range(r):
            if r.start_line < 1:
                return String("a range starts at line 1 or later")
            if r.start_line > r.end_line or (
                r.start_line == r.end_line
                and r.start_col != 0
                and r.end_col != 0
                and r.start_col > r.end_col
            ):
                return String("a range does not end before it starts")
            return None
        case .fused(locs):
            if len(locs) < 2:
                return String("a fused location fuses at least two")
            return None
        case _:
            return None
