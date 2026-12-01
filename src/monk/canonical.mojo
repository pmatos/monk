"""The canonical text of a module, compared with a file or streamed out,
never held whole: the port of funk's `canonical.rs`. The canonical text of
nested regions grows with the square of their depth, so it can be far
larger than the file it comes from
(`docs/decisions/rust-ir-and-tools-monk.md#monk-fmt`).
"""

from monk_ir.ir.module import Module
from monk_ir.text.stream import Sink, write_module

from monk.json import escape
from monk.streams import Output


def is_canonical(m: Module, bytes: Span[Byte, _]) -> Bool:
    """Whether `bytes` are the canonical text of `m`. The printer stops at
    the first byte that differs."""
    var rest = Rest(bytes)
    return write_module(rest, m) and rest.at == len(rest.bytes)


struct Rest[origin: ImmOrigin](Sink):
    """The bytes of a file that the printed text has not reached yet. A
    piece that does not match them fails."""

    var bytes: Span[Byte, Self.origin]
    """The whole file."""
    var at: Int
    """How many of its bytes the printed text has matched."""

    def __init__(out self, bytes: Span[Byte, Self.origin]):
        """The file `bytes`, none matched yet."""
        self.bytes = bytes
        self.at = 0

    def put(mut self, piece: StringSpan) -> Bool:
        """Matches `piece` against the next bytes of the file."""
        var p = piece.as_bytes()
        if len(p) > len(self.bytes) - self.at:
            return False
        for i in range(len(p)):
            if p[i] != self.bytes[self.at + i]:
                return False
        self.at += len(p)
        return True


struct TextSink(Sink):
    """A sink that keeps the text it is given, escaped for a JSON string
    when asked."""

    var text: String
    """The text so far."""
    var json: Bool
    """Whether each piece is escaped for a JSON string."""

    def __init__(out self, json: Bool):
        """An empty text."""
        self.text = String()
        self.json = json

    def put(mut self, piece: StringSpan) -> Bool:
        """Appends `piece`."""
        if self.json:
            escape(self.text, piece)
        else:
            self.text += piece
        return True


def printed(m: Module) -> String:
    """The canonical text of a module, written piece by piece."""
    var sink = TextSink(False)
    _ = write_module(sink, m)
    return sink.text.copy()


def json_text(m: Module) -> String:
    """The canonical text of a module as it appears inside a JSON string,
    written piece by piece. Each piece is whole characters, so escaping
    piece by piece escapes the whole text."""
    var sink = TextSink(True)
    _ = write_module(sink, m)
    return sink.text.copy()


comptime STREAM_CAPACITY = 1 << 16
"""The buffer of a text streamed to standard output, as funk's `stream`
has it, so that a text written in many small pieces costs few writes."""


struct Streamed[origin: MutOrigin](Sink):
    """Text on its way to standard output through a buffer of
    `STREAM_CAPACITY` bytes, as Rust's `BufWriter` holds it, escaped for a
    JSON string when asked. The first failed write stops it."""

    var out: Pointer[Output, Self.origin]
    """The stream the text goes to."""
    var buf: List[Byte]
    """Bytes not yet passed on."""
    var json: Bool
    """Whether each piece is escaped for a JSON string."""
    var error: Int
    """The errno of the first failed write, or 0."""

    def __init__(out self, out_: Pointer[Output, Self.origin], json: Bool):
        """A buffer onto `out_`."""
        self.out = out_
        self.buf = List[Byte]()
        self.json = json
        self.error = 0

    def put(mut self, piece: StringSpan) -> Bool:
        """Buffers `piece`, escaped when asked."""
        if self.json:
            var e = String()
            escape(e, piece)
            return self.raw(e)
        return self.raw(piece)

    def raw(mut self, text: StringSpan) -> Bool:
        """Buffers `text` as it is: flushes the buffer first if it does not
        fit, and passes on at once a text that the buffer could not hold."""
        if self.error != 0:
            return False
        var data = text.as_bytes()
        if len(self.buf) + len(data) > STREAM_CAPACITY:
            if not self.flush_buffer():
                return False
        if len(data) >= STREAM_CAPACITY:
            self.error = self.out[].write(data)
            return self.error == 0
        self.buf.extend(data)
        return True

    def flush_buffer(mut self) -> Bool:
        """Passes the buffer on to the stream."""
        if self.error != 0:
            return False
        if len(self.buf) > 0:
            self.error = self.out[].write(Span(self.buf))
            self.buf.clear()
        return self.error == 0

    def finish(mut self) -> Int:
        """Passes on the buffer and flushes the stream, as `stream` ends.
        Returns 0, or the errno of the first failed write."""
        if self.flush_buffer():
            self.error = self.out[].flush()
        return self.error
