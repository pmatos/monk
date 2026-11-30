"""Every call into libc that monk makes.

The unsafe-code check lets `external_call` and a buffer's `unsafe_ptr`
through in this module only, as the human ruled on 2026-11-30 (#1): monk
needs libc for what Mojo's standard library leaves out, such as a write that
reports its error. Each call says why it is safe. Everything else in monk
calls these functions.
"""

from std.ffi import c_int, c_ssize_t, external_call, get_errno

comptime EINTR = 4
comptime EBADF = 9
comptime EPIPE = 32
comptime F_GETFD = 1
comptime F_DUPFD_CLOEXEC = 1030
comptime FD_CLOEXEC = 1
comptime O_RDWR = 2


def errno() -> Int:
    """The calling thread's errno."""
    return Int(get_errno().value)


def write_all(fd: Int, data: Span[Byte, _]) -> Int:
    """Writes all of `data` to the descriptor `fd`. Returns 0, or the errno
    of the write that failed."""
    var done = 0
    var bytes = data
    while done < len(bytes):
        var rest = bytes[done:]
        # Safe: write reads at most len(rest) bytes from rest's own buffer,
        # which lives until the call returns.
        var n = external_call["write", c_ssize_t](
            c_int(fd), rest.unsafe_ptr(), len(rest)
        )
        if n < 0:
            var e = errno()
            if e == EINTR:
                continue
            return e
        done += Int(n)
    return 0


def read(fd: Int, mut buf: List[Byte]) -> Int:
    """Reads at most len(buf) bytes from the descriptor `fd` into the start
    of `buf`. Returns how many it read, 0 at the end of the input, or minus
    the errno."""
    # Safe: read writes at most len(buf) bytes into buf's own buffer, which
    # lives until the call returns.
    var n = external_call["read", c_ssize_t](
        c_int(fd), buf.unsafe_ptr(), len(buf)
    )
    if n < 0:
        return -errno()
    return Int(n)


def dup(fd: Int) -> Int:
    """A duplicate of the descriptor `fd`, numbered 3 or more and closed on
    exec, as Rust's `try_clone_to_owned` makes it for funk; or minus its
    errno."""
    # Safe: fcntl with F_DUPFD_CLOEXEC takes and returns plain integers.
    var n = external_call["fcntl", c_int](
        c_int(fd), c_int(F_DUPFD_CLOEXEC), c_int(3)
    )
    if n < 0:
        return -errno()
    return Int(n)


def is_cloexec(fd: Int) -> Bool:
    """Whether the open descriptor `fd` is closed on exec."""
    # Safe: fcntl with F_GETFD takes and returns plain integers. Every call
    # passes three, as one declaration of fcntl serves them all.
    var n = external_call["fcntl", c_int](c_int(fd), c_int(F_GETFD), c_int(0))
    return n >= 0 and (Int(n) & FD_CLOEXEC) != 0


def is_open(fd: Int) -> Bool:
    """Whether the descriptor `fd` is open."""
    # Safe: fcntl with F_GETFD takes and returns plain integers.
    var n = external_call["fcntl", c_int](c_int(fd), c_int(F_GETFD), c_int(0))
    return n >= 0 or errno() != EBADF


def open_dev_null() -> Int:
    """A new descriptor on /dev/null, open for reading and writing, or minus
    its errno."""
    var path = String("/dev/null")
    # Safe: open reads the path, a C string that lives until the call
    # returns.
    var n = external_call["open", c_int](path.as_c_string_span(), c_int(O_RDWR))
    if n < 0:
        return -errno()
    return Int(n)


def close(fd: Int):
    """Closes the descriptor `fd`."""
    # Safe: close takes a plain integer.
    _ = external_call["close", c_int](c_int(fd))


def strerror(code: Int) -> String:
    """The message that glibc gives for the errno `code`, as Rust prints
    it for funk."""
    var buf = List[Byte](length=256, fill=0)
    # Safe: __xpg_strerror_r writes at most len(buf) bytes, a NUL included,
    # into buf's own buffer.
    var rc = external_call["__xpg_strerror_r", c_int](
        c_int(code), buf.unsafe_ptr(), len(buf)
    )
    if rc != 0:
        return String("Unknown error ", code)
    var end = 0
    while end < len(buf) and buf[end] != 0:
        end += 1
    return String(from_utf8_lossy=Span(buf)[:end])
