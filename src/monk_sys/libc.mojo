"""Every call into libc that monk makes.

The unsafe-code check lets `external_call` and a buffer's `unsafe_ptr`
through in this module only, as the human ruled on 2026-11-30 (#1): monk
needs libc for what Mojo's standard library leaves out, such as a write that
reports its error. Each call says why it is safe. Everything else in monk
calls these functions: the driver, `monk`, and the backend,
`monk_x86_64`, which is why this module is a package of its own.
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


def dup2(fd: Int, onto: Int) -> Int:
    """Makes the descriptor `onto` a duplicate of `fd`, closing what `onto`
    was open on, as libc's `dup2` does. Returns 0, or the errno."""
    # Safe: dup2 takes and returns plain integers.
    var n = external_call["dup2", c_int](c_int(fd), c_int(onto))
    if n < 0:
        return errno()
    return 0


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
    return open_path("/dev/null", O_RDWR)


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


def os_error(code: Int) -> String:
    """The text of the errno `code`, as Rust prints an `io::Error`."""
    return String(strerror(code), " (os error ", code, ")")


comptime O_RDONLY = 0
comptime O_WRONLY = 1
comptime O_CREAT = 0o100
comptime O_EXCL = 0o200
comptime O_TRUNC = 0o1000
comptime O_CLOEXEC = 0o2000000
comptime EEXIST = 17
comptime SIGPIPE = 13
comptime SIG_IGN = 1
comptime PATH_MAX = 4096
comptime S_IFMT = 0o170000
comptime S_IFREG = 0o100000


def open_path(path: String, flags: Int, mode: Int = 0) -> Int:
    """A new descriptor on `path`, opened with `flags` and, for a new file,
    the permissions `mode`; or minus the errno."""
    var c = path.copy()
    # Safe: open reads the path, a C string that lives until the call
    # returns; flags and mode are plain integers. Every call passes the
    # mode, as one declaration of open serves them all.
    var n = external_call["open", c_int](
        c.as_c_string_span(), c_int(flags), c_int(mode)
    )
    if n < 0:
        return -errno()
    return Int(n)


def realpath(path: String, mut resolved: String) -> Int:
    """Sets `resolved` to the absolute path of `path` with no symbolic link,
    `.` or `..`, as Rust's `canonicalize` gives it. Returns 0, or the
    errno."""
    var c = path.copy()
    var buf = List[Byte](length=PATH_MAX, fill=0)
    # Safe: realpath reads the path, a C string, and writes at most
    # PATH_MAX bytes, a NUL included, into buf's own buffer; both live
    # until the call returns.
    var r = external_call["realpath", Int](
        c.as_c_string_span(), buf.unsafe_ptr()
    )
    if r == 0:
        return errno()
    var end = 0
    while end < len(buf) and buf[end] != 0:
        end += 1
    resolved = String(from_utf8_lossy=Span(buf)[:end])
    return 0


def stat_mode(path: String, mut mode: Int) -> Int:
    """Sets `mode` to the `st_mode` of `path`, following symbolic links.
    Returns 0, or the errno."""
    var c = path.copy()
    var buf = List[Byte](length=256, fill=0)
    # Safe: stat reads the path, a C string, and writes a struct stat, 144
    # bytes on x86-64 Linux, into buf's own buffer of 256 bytes; both live
    # until the call returns.
    var rc = external_call["stat", c_int](
        c.as_c_string_span(), buf.unsafe_ptr()
    )
    if rc != 0:
        return errno()
    # st_mode is the 32-bit word at offset 24 of x86-64 Linux's struct stat.
    mode = (
        Int(buf[24])
        | (Int(buf[25]) << 8)
        | (Int(buf[26]) << 16)
        | (Int(buf[27]) << 24)
    )
    return 0


def fchmod(fd: Int, mode: Int) -> Int:
    """Gives the open file `fd` the permissions `mode`. Returns 0, or the
    errno."""
    # Safe: fchmod takes plain integers.
    var rc = external_call["fchmod", c_int](c_int(fd), c_int(mode))
    return errno() if rc != 0 else 0


def fsync(fd: Int) -> Int:
    """Syncs the open file `fd` to its device. Returns 0, or the errno."""
    # Safe: fsync takes a plain integer.
    var rc = external_call["fsync", c_int](c_int(fd))
    return errno() if rc != 0 else 0


def rename(old: String, new: String) -> Int:
    """Renames `old` to `new`, replacing `new`. Returns 0, or the errno."""
    var a = old.copy()
    var b = new.copy()
    # Safe: rename reads two C strings that live until the call returns.
    var rc = external_call["rename", c_int](
        a.as_c_string_span(), b.as_c_string_span()
    )
    return errno() if rc != 0 else 0


def unlink(path: String) -> Int:
    """Removes the name `path`. Returns 0, or the errno."""
    var c = path.copy()
    # Safe: unlink reads a C string that lives until the call returns.
    var rc = external_call["unlink", c_int](c.as_c_string_span())
    return errno() if rc != 0 else 0


def mkdir(path: String, mode: Int) -> Int:
    """Creates the directory `path` with the permissions `mode`, less the
    umask. Returns 0, or the errno."""
    var c = path.copy()
    # Safe: mkdir reads a C string that lives until the call returns, and
    # takes the mode as a plain integer.
    var rc = external_call["mkdir", c_int](c.as_c_string_span(), c_int(mode))
    return errno() if rc != 0 else 0


def rmdir(path: String) -> Int:
    """Removes the empty directory `path`. Returns 0, or the errno."""
    var c = path.copy()
    # Safe: rmdir reads a C string that lives until the call returns.
    var rc = external_call["rmdir", c_int](c.as_c_string_span())
    return errno() if rc != 0 else 0


def getpid() -> Int:
    """The process's id."""
    # Safe: getpid takes nothing and returns a plain integer.
    return Int(external_call["getpid", c_int]())


def wait_status(pid: Int) -> Int:
    """Waits for the child process `pid` to end. Returns its wait status,
    as `waitpid` gives it, with the flag of a core dump that Mojo's
    `Process.wait` leaves out; or minus the errno."""
    var buf = List[Byte](length=4, fill=0)
    while True:
        # Safe: waitpid writes one int, 4 bytes, into buf's own buffer of 4
        # bytes, which lives until the call returns; pid and the options
        # are plain integers.
        var rc = external_call["waitpid", c_int](
            c_int(pid), buf.unsafe_ptr(), c_int(0)
        )
        if rc >= 0:
            break
        var e = errno()
        if e != EINTR:
            return -e
    return (
        Int(buf[0])
        | (Int(buf[1]) << 8)
        | (Int(buf[2]) << 16)
        | (Int(buf[3]) << 24)
    )


def ignore_sigpipe():
    """Ignores SIGPIPE, as Rust's runtime does before `main`, so that a
    write to a closed pipe fails with `EPIPE` instead of killing monk."""
    # Safe: signal takes the signal's number and SIG_IGN, the handler 1,
    # which the kernel reads as "ignore" and never calls.
    _ = external_call["signal", Int](c_int(SIGPIPE), SIG_IGN)


comptime SIGILL = 4
comptime SIGTRAP = 5
comptime SIGABRT = 6


def exit_two(sig: c_int):
    """A signal handler that ends the process with exit status 2."""
    # Safe: _exit takes a plain integer and is safe in a signal handler.
    _ = external_call["_exit", NoneType](c_int(2))


def exit_two_on_panic():
    """Makes a panic end monk with exit status 2, as the `catch_unwind` in
    funk's `main` does, instead of a signal (#28). Mojo's `abort`, which
    the port's `expect` and `unreachable!` use, and its runtime's own
    checks print their message and then trap, which raises SIGILL; libc's
    `abort` raises SIGABRT. Each of those, and SIGTRAP, now exits 2."""
    var handler: def(c_int) thin -> None = exit_two
    for sig in [SIGILL, SIGTRAP, SIGABRT]:
        # Safe: bsd_signal stores a pointer to exit_two, a function that
        # lives as long as the program. bsd_signal is glibc's signal under
        # another name: ignore_sigpipe declares signal with a handler of
        # type Int, and one program may not declare it with two types.
        _ = external_call["bsd_signal", Int](c_int(sig), handler)


def raise_abort():
    """Ends the process by SIGABRT, through libc's `abort`, which does not
    return."""
    # Safe: abort takes nothing.
    external_call["abort", NoneType]()


def run_shell(command: String) -> Int:
    """Runs `command` with `sh -c` and waits for it. Returns its exit
    status, or 128 plus the number of the signal that ended it, or -1 when
    no shell could run."""
    var c = command.copy()
    # Safe: system reads a C string that lives until the call returns.
    var st = Int(external_call["system", c_int](c.as_c_string_span()))
    if st < 0:
        return -1
    if (st & 0x7F) != 0:
        return 128 + (st & 0x7F)
    return (st >> 8) & 0xFF
