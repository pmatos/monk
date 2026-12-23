"""What a panic of funk's becomes in monk: a message on standard error and
exit status 2.

funk's `main` catches a panic, which Rust's runtime has already reported on
standard error, and exits with status 2 (#28). Mojo's `abort` writes its
message to standard output and then traps, so the port's `expect` and
`unreachable!` call `panic` instead, which writes to standard error and
then raises SIGABRT. monk's `main` sets `exit_two_on_panic` in
`monk_sys.libc`, which turns that signal, and the trap of a failed check of
Mojo's runtime such as the value of an empty `Optional`, into exit status
2. monk's `run` moves its standard output off descriptor 1
(`move_stdout` in `monk.streams`), so the message of such a check goes to
standard error too (#37). A program that does not set it, such as a fuzz target, ends by the
signal, as a panic aborts under cargo-fuzz.
"""

from std.reflection import call_location
from std.sys import exit

from monk_sys.libc import raise_abort, write_all


def from_src(path: String) -> String:
    """`path` from the last directory `src/` in it, as Rust names the file
    of a panic from its workspace, or the whole `path` when it has none."""
    var at = path.rfind("/src/")
    if not at:
        return path
    return String(path[byte = at.value() + 1 :])


@always_inline
def panic(message: String) -> Never:
    """Writes `message` to standard error, after the place of the call, as
    Rust reports a panic, and raises SIGABRT."""
    var text = String(
        "thread 'main' panicked at ",
        from_src(String(call_location())),
        ":\n",
        message,
        "\n",
    )
    _ = write_all(2, text.as_bytes())
    raise_abort()
    # Not reached: raise_abort does not return, and exit gives panic its type.
    exit(2)
