"""The standard input, output and error of monk, as funk's streams.rs has them
(`docs/decisions/rust-ir-and-tools-monk.md#standard-streams`).

monk reads and writes each standard stream through a duplicate of its
descriptor, so that `EBADF`, from a descriptor that is open in the wrong
mode, is an error like any other. Standard output is buffered by line, and
standard error is not buffered, as in Rust's standard library.
"""

from monk_sys.libc import (
    EINTR,
    O_CLOEXEC,
    O_RDONLY,
    close,
    dup,
    dup2,
    open_path,
    os_error,
    read,
    write_all,
)

comptime NEWLINE = Byte(10)

comptime LINE_CAPACITY = 1024
"""The size of the buffer of standard output, as Rust's `LineWriter` has it."""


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


def read_file(path: String) raises -> List[Byte]:
    """The bytes of the file `path`, as Rust's `fs::read` gives them.
    Raises the text of the error that stops the read."""
    var fd = open_path(path, O_RDONLY | O_CLOEXEC)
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

    def __init__(out self, *, owning: Int, by_line: Bool):
        """A stream on `owning`, a duplicate that the stream now owns and
        closes, or minus the errno of the dup that made it."""
        self.fd = owning
        self.by_line = by_line
        self.pending = List[Byte]()

    def write(mut self, data: Span[Byte, _]) -> Int:
        """Writes `data`. Returns 0, or the errno of the failed write. A
        stream buffered by line passes on, at once, every line that `data`
        ends, and keeps the rest in a buffer of `LINE_CAPACITY` bytes, as
        Rust's `LineWriter` does: a rest too large for the buffer is passed
        on at once too."""
        if self.fd < 0:
            return -self.fd
        if not self.by_line:
            return write_all(self.fd, data)
        var end = len(data)
        while end > 0 and data[end - 1] != NEWLINE:
            end -= 1
        if end > 0:
            var e = self.flush()
            if e != 0:
                return e
            e = write_all(self.fd, data[:end])
            if e != 0:
                return e
            return self.buffer(data[end:])
        var n = len(self.pending)
        if n > 0 and self.pending[n - 1] == NEWLINE:
            var e = self.flush()
            if e != 0:
                return e
        return self.buffer(data)

    def buffer(mut self, data: Span[Byte, _]) -> Int:
        """Buffers `data`, which ends no line, as Rust's `BufWriter` does:
        flushes the buffer first if `data` does not fit, and passes on at
        once data that the buffer could not hold."""
        if len(self.pending) + len(data) > LINE_CAPACITY:
            var e = self.flush()
            if e != 0:
                return e
        if len(data) >= LINE_CAPACITY:
            return write_all(self.fd, data)
        self.pending.extend(data)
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


def move_stdout() -> Int:
    """Moves standard output off descriptor 1, which then writes to standard
    error, and returns the descriptor that monk's standard output is now on:
    a duplicate of descriptor 1, closed on exec, or minus the errno of the
    dup, which leaves descriptor 1 as it was. `run` in `monk.driver`
    calls it once, before it runs a command, and hands the result to
    `stdout`.

    Mojo's `abort`, and the runtime's own checks such as the value of an
    empty `Optional`, write their message to descriptor 1, and no option
    of Mojo's sends it elsewhere. funk reported every panic on standard
    error, so this keeps such a message out of monk's output, such as the
    text that `monk fmt` writes (#37)."""
    var fd = dup(1)
    if fd >= 0:
        # Descriptor 2 is open, as main opens /dev/null on it if it was
        # closed, so this fails only if the kernel cannot do it. Then
        # descriptor 1 stays as it was, and monk's output is still right.
        _ = dup2(2, 1)
    return fd


def stdout(moved: Int) -> Output:
    """Standard output, buffered by line, on `moved`, the descriptor that
    `move_stdout` returned, which the stream now owns."""
    return Output(owning=moved, by_line=True)


def stderr() -> Output:
    """Standard error, not buffered."""
    return Output(2, False)
