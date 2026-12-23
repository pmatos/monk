"""A program that sets monk's handling of a panic, and moves its standard
output off descriptor 1, as monk's `main` does, and then panics in the way
that its one argument names: `panic`, the port's `panic`; `value`, the
value of an empty `Optional`, a check of Mojo's runtime, after a line on
standard output; or `bare`, the port's `panic` without that handling.
test_panic.mojo builds and runs it."""

from std.sys import argv

from monk.streams import move_stdout, stdout
from monk_sys.libc import exit_two_on_panic
from monk_sys.panic import panic


def main():
    """Panics as the argument says."""
    var mode = String(argv()[1])
    if mode == "bare":
        panic("a bug")
    exit_two_on_panic()
    var out = stdout(move_stdout())
    if mode == "panic":
        panic("a bug")
    _ = out.write("before the check\n")
    var empty = Optional[Int](None)
    print(empty.value())
