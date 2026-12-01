"""Reading and writing whole files, as Rust's `fs::read` and `fs::write`
do for funk's `build_program`, through `monk_sys.libc`, so that an error
reads as Rust prints an `io::Error`: `No such file or directory (os error
2)`.
"""

from monk_sys.libc import (
    EINTR,
    O_CLOEXEC,
    O_CREAT,
    O_RDONLY,
    O_TRUNC,
    O_WRONLY,
    close,
    open_path,
    os_error,
    read,
    write_all,
)


def read_file(path: String) raises -> List[Byte]:
    """The bytes of the file `path`. Raises the text of the error that
    stops the read."""
    var fd = open_path(path, O_RDONLY | O_CLOEXEC)
    if fd < 0:
        raise Error(os_error(-fd))
    var out = List[Byte]()
    var buf = List[Byte](length=1 << 16, fill=0)
    while True:
        var n = read(fd, buf)
        if n == -EINTR:
            continue
        if n < 0:
            close(fd)
            raise Error(os_error(-n))
        if n == 0:
            close(fd)
            return out^
        out.extend(Span(buf)[:n])


def write_file(path: String, text: String) raises:
    """Writes `text` to the file `path`, which it creates, with the
    permissions 0o666 less the umask, or truncates. Raises the text of the
    error that stops the write."""
    var fd = open_path(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0o666)
    if fd < 0:
        raise Error(os_error(-fd))
    var e = write_all(fd, text.as_bytes())
    close(fd)
    if e != 0:
        raise Error(os_error(e))
