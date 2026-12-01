"""The standard input, output and error of monk, as funk's streams.rs has them
(`docs/decisions/rust-ir-and-tools-monk.md#standard-streams`).

monk reads and writes each standard stream through a duplicate of its
descriptor, so that `EBADF`, from a descriptor that is open in the wrong
mode, is an error like any other. Standard output is buffered by line, and
standard error is not buffered, as in Rust's standard library.
"""

from monk_sys.libc import EINTR, close, dup, read, strerror, write_all

comptime NEWLINE = Byte(10)


def os_error(code: Int) -> String:
    """The text of the errno `code`, as Rust prints an `io::Error`."""
    return String(strerror(code), " (os error ", code, ")")


def read_fd(fd: Int) raises -> List[Byte]:
    """Every byte that is left to read on the descriptor `fd`. Raises the
    text of the error that stops the read."""
    var out = List[Byte]()
    var buf = List[Byte](length=1 << 16, fill=0)
    while True:
        var n = read(fd, buf)
        if n == -EINTR:
            continue
        if n < 0:
            raise Error(os_error(-n))
        if n == 0:
            return out^
        out.extend(Span(buf)[:n])


def read_stdin() raises -> List[Byte]:
    """The bytes of standard input. Raises the text of the error that stops
    the read."""
    var fd = dup(0)
    if fd < 0:
        raise Error(os_error(-fd))
    try:
        var bytes = read_fd(fd)
        close(fd)
        return bytes^
    except e:
        close(fd)
        raise e^


struct Output(Movable):
    """A standard stream that monk writes, or the errno that keeps monk from
    using it, which every write then returns."""

    var fd: Int
    """The duplicate descriptor, or minus the errno of the dup."""
    var by_line: Bool
    """Whether writes are buffered by line."""
    var pending: List[Byte]
    """Bytes written but not yet passed to the descriptor."""

    def __init__(out self, fd: Int, by_line: Bool):
        """A stream on a duplicate of the descriptor `fd`."""
        self.fd = dup(fd)
        self.by_line = by_line
        self.pending = List[Byte]()

    def write(mut self, data: Span[Byte, _]) -> Int:
        """Writes `data`. Returns 0, or the errno of the failed write. A
        stream buffered by line passes on every line that `data` ends."""
        if self.fd < 0:
            return -self.fd
        if not self.by_line:
            return write_all(self.fd, data)
        self.pending.extend(data)
        var end = len(self.pending)
        while end > 0 and self.pending[end - 1] != NEWLINE:
            end -= 1
        if end == 0:
            return 0
        var e = write_all(self.fd, Span(self.pending)[:end])
        if e != 0:
            return e
        var rest = List[Byte](Span(self.pending)[end:])
        self.pending = rest^
        return 0

    def write(mut self, text: StringSpan) -> Int:
        """Writes the bytes of `text`."""
        return self.write(text.as_bytes())

    def flush(mut self) -> Int:
        """Passes on every buffered byte. Returns 0, or the errno of the
        failed write."""
        if self.fd < 0 or len(self.pending) == 0:
            return 0
        var e = write_all(self.fd, Span(self.pending))
        if e == 0:
            self.pending.clear()
        return e

    def __deinit__(deinit self):
        """Flushes the stream, as Rust's `LineWriter` does when dropped,
        and closes the duplicate."""
        if self.fd >= 0:
            if len(self.pending) > 0:
                _ = write_all(self.fd, Span(self.pending))
            close(self.fd)


def stdout() -> Output:
    """Standard output, buffered by line."""
    return Output(1, True)


def stderr() -> Output:
    """Standard error, not buffered."""
    return Output(2, False)
