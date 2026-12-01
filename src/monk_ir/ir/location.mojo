"""Locations and the location table (H8, ADR-2026-10-29-2013;
`lean/Koan/Syntax/Location.lean`): the port of funk's `ir/location.rs`.

Every op holds a location reference, a number, and the module's location
table gives the location each number stands for. References, lines and
columns are below `2^32` (N3), so they are `UInt32`.
"""


from monk_ir.ir.attr import write_commas
from monk_ir.text.chars import quote
from monk_sys.panic import panic


@fieldwise_init
struct LocRef(Comparable, Equatable, ImplicitlyCopyable, Movable, Writable):
    """A location reference: the key of an entry in the location table,
    written `@N`. References are the producer's: stored and printed as
    given."""

    var value: UInt32
    """The reference's number."""

    def __lt__(self, other: Self) -> Bool:
        """Whether this reference's number is below `other`'s."""
        return self.value < other.value

    def write_to(self, mut writer: Some[Writer]):
        """Writes `@N`."""
        writer.write("@", self.value)


@fieldwise_init
struct SourceRange(Copyable, Equatable, Movable):
    """A range of source text, written `"file":l:c to l:c`. Lines count from
    1, columns count UTF-8 bytes from 1, column 0 is an unknown column, and
    the end is exclusive."""

    var file: String
    """The source file."""
    var start_line: UInt32
    """The first line."""
    var start_col: UInt32
    """The first column."""
    var end_line: UInt32
    """The line of the end."""
    var end_col: UInt32
    """The column just after the last byte."""


@fieldwise_init
struct CallSite(Copyable, Equatable, Movable):
    """The location of an op that came from inlining."""

    var callee: LocRef
    """The location in the inlined function."""
    var caller: LocRef
    """The location of the call."""


__union Location(Copyable, Equatable, Movable):
    """A location: where an op came from. Every kind but `unknown` and
    `range` is built from other entries of the table, by reference."""

    case unknown()
    case range(SourceRange)
    case name(String)
    case call_site(CallSite)
    case fused(List[LocRef])
    case derived(LocRef)


def location_refs(loc: Location) -> List[LocRef]:
    """The references that `loc` is built from."""
    match loc:
        case .unknown():
            return List[LocRef]()
        case .range(_):
            return List[LocRef]()
        case .name(_):
            return List[LocRef]()
        case .call_site(c):
            return [c.callee, c.caller]
        case .fused(locs):
            return locs.copy()
        case .derived(src):
            return [src]


def write_location(mut writer: Some[Writer], loc: Location):
    """Writes the canonical text of `loc`."""
    match loc:
        case .unknown():
            writer.write("unknown")
        case .range(r):
            writer.write(
                quote(r.file),
                ":",
                r.start_line,
                ":",
                r.start_col,
                " to ",
                r.end_line,
                ":",
                r.end_col,
            )
        case .name(n):
            writer.write("name(", quote(n), ")")
        case .call_site(c):
            writer.write("callsite(", c.callee, " at ", c.caller, ")")
        case .fused(locs):
            writer.write("fused(")
            write_commas(writer, locs)
            writer.write(")")
        case .derived(src):
            writer.write("derived(", src, ")")


@fieldwise_init
struct LocEntry(Copyable, Equatable, Movable):
    """An entry of the location table."""

    var key: LocRef
    """The entry's reference."""
    var loc: Location
    """The location that the reference stands for."""


@fieldwise_init
struct LocTable(Copyable, Equatable, Movable):
    """The location table: entries from a reference to a location, kept and
    printed in the order they are stored."""

    var entries: List[LocEntry]
    """The entries, in order."""

    def __init__(out self):
        """An empty table."""
        self.entries = List[LocEntry]()

    def push(mut self, var loc: Location) -> LocRef:
        """Adds `loc` under the reference after the last one, `@0` for the
        first, and returns that reference. Aborts if the last reference is
        already the largest."""
        var next: UInt32 = 0
        if len(self.entries) > 0:
            var last = self.entries[len(self.entries) - 1].key.value
            if last == UInt32.max:
                panic("no location reference comes after @4294967295")
            next = last + 1
        self.entries.append(LocEntry(LocRef(next), loc^))
        return LocRef(next)

    def insert(mut self, r: LocRef, var loc: Location) -> LocRef:
        """Adds `loc` under the reference `r`, after the existing entries."""
        self.entries.append(LocEntry(r, loc^))
        return r

    def get(self, r: LocRef) -> Optional[Location]:
        """The location that `r` stands for: its first entry."""
        for e in self.entries:
            if e.key == r:
                return e.loc.copy()
        return None
