"""Location tables that validation rejects but the text writes and reads
back (pmatos/funk#146): the port of funk's `generate/wellformed/locs.rs`.

A valid table has entries in increasing order of reference, each built only
from entries before it, with well-formed ranges and fused locations of two
or more references (`LocTable.Valid` in
`lean/Koan/Validation/LocTable.lean`). A well-formed one needs only that its
numbers are below `2^32`, which every `UInt32` is.
"""


from monk_ir.generate.draw import pick, range_loc, saturating_add, string
from monk_ir.generate.rng import Rng
from monk_ir.ir.location import (
    CallSite,
    LocEntry,
    LocRef,
    LocTable,
    Location,
    SourceRange,
)
from monk_sys.panic import panic


def next_key(mut rng: Rng, t: LocTable) -> LocRef:
    """A reference after the table's last one, or any reference when none
    is."""
    if len(t.entries) == 0:
        return LocRef(0)
    var last = t.entries[len(t.entries) - 1].key.value
    var step = UInt32(1 + rng.below(3))
    if last > UInt32.max - step:
        return LocRef(UInt32(rng.next_u64()))
    return LocRef(last + step)


def some_key(mut rng: Rng, t: LocTable) -> LocRef:
    """A reference in the table, or any reference when it has none."""
    if len(t.entries) == 0:
        return LocRef(UInt32(rng.next_u64()))
    return t.entries[pick(rng, len(t.entries))].key


def add_short_fused(mut rng: Rng, mut t: LocTable):
    """Adds `fused()` or `fused(@k)`: a fused location of fewer than two
    references."""
    var refs = List[LocRef]()
    if not rng.one_in(2):
        refs.append(some_key(rng, t))
    var key = next_key(rng, t)
    _ = t.insert(key, Location.fused(refs^))


def bad_range(mut rng: Rng) -> Location:
    """A source range that is not well formed: one that starts at line 0,
    ends on a line before its start, or ends on its line at a column before
    its start."""
    var loc = range_loc(rng)
    var r: SourceRange
    match loc:
        case .range(x):
            r = x.copy()
        case _:
            panic(
                "internal error: entered unreachable code: range gives a range"
            )
    var line = r.start_line if r.start_line > 2 else UInt32(2)
    var k = rng.below(3)
    if k == 0:
        r.start_line = 0
    elif k == 1:
        r.start_line = line
        r.end_line = line - 1 - UInt32(rng.below(UInt64(line - 1)))
    else:
        r.start_col = r.start_col if r.start_col > 2 else UInt32(2)
        r.end_line = r.start_line
        r.end_col = 1
    return Location.range(r^)


def break_table(mut rng: Rng, mut t: LocTable):
    """Breaks the table in one to three ways: two entries out of order, a
    reference given twice, an entry that refers to itself, to a later one or
    to none, a range that is not well formed, or an entry gone, which leaves
    the ops that refer to it with no location."""
    for _ in range(Int(1 + rng.below(3))):
        var n = len(t.entries)
        var k = rng.below(5)
        if k == 0 and n >= 2:
            var i = Int(rng.below(UInt64(n - 1)))
            var j = i + 1 + Int(rng.below(UInt64(n - i - 1)))
            var a = t.entries[i].copy()
            t.entries[i] = t.entries[j].copy()
            t.entries[j] = a^
        elif k == 1 and n >= 1:
            var key = some_key(rng, t)
            var loc: Location
            if rng.one_in(2):
                loc = Location.unknown()
            else:
                loc = Location.name(string(rng))
            var at = Int(rng.below(UInt64(n + 1)))
            t.entries.insert(at, LocEntry(key, loc^))
        elif k == 2:
            var key = next_key(rng, t)
            var later = LocRef(
                saturating_add(key.value, UInt32(1 + rng.below(5)))
            )
            var c = rng.below(3)
            var loc: Location
            if c == 0:
                loc = Location.derived(key)
            elif c == 1:
                loc = Location.call_site(CallSite(later, some_key(rng, t)))
            else:
                loc = Location.fused([some_key(rng, t), later, key])
            _ = t.insert(key, loc^)
        elif k == 3:
            var key = next_key(rng, t)
            _ = t.insert(key, bad_range(rng))
        elif n >= 1:
            _ = t.entries.pop(Int(rng.below(UInt64(n))))
        else:
            var key = next_key(rng, t)
            _ = t.insert(key, Location.derived(LocRef(UInt32(rng.next_u64()))))
