"""Positions in a text and parse errors (`TextPos` in
`lean/Koan/Text/RoundTrip.lean`): the port of what funk's `text/mod.rs`
declares.
"""


@fieldwise_init
struct TextPos(Comparable, ImplicitlyCopyable, Movable, Writable):
    """A position in a text: a line from 1, and a column in UTF-8 bytes from
    1."""

    var line: Int
    """The line, from 1."""
    var col: Int
    """The column, in UTF-8 bytes from 1."""

    def __lt__(self, other: Self) -> Bool:
        """Whether this position comes before `other`."""
        return self.line < other.line or (
            self.line == other.line and self.col < other.col
        )

    def __eq__(self, other: Self) -> Bool:
        """Whether the two positions are the same."""
        return self.line == other.line and self.col == other.col

    def write_to(self, mut writer: Some[Writer]):
        """Writes `line:col`."""
        writer.write(self.line, ":", self.col)


@fieldwise_init
struct ParseError(Copyable, Equatable, Movable, Writable):
    """Why the parser rejects a text, and where. The reason is for people;
    tools compare only whether a text is rejected."""

    var pos: TextPos
    """Where the reason applies."""
    var reason: String
    """Why the text is rejected."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes `line:col: reason`."""
        writer.write(self.pos, ": ", self.reason)
