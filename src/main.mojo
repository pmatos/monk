"""The entry point of the `monk` executable. It lives outside the package
`monk`, which `mojo precompile` checks, since a package may not hold a
`main()`.

Before `run`, it does what Rust's runtime does before funk's `main`: it
opens `/dev/null` on each of the standard descriptors 0 to 2 that is
closed (ADR-2026-11-09-1603), and ignores SIGPIPE, so that a write to a
closed pipe fails with `EPIPE`. As funk's `main` catches a panic, a
panic exits with status 2. An argument that is not UTF-8 is a usage
error.
"""

from std.sys import exit

from monk_ir.text.parse import utf8_valid_up_to

from monk.args import os_debug, raw_args
from monk.cli import USAGE
from monk.driver import run
from monk_sys.libc import (
    exit_two_on_panic,
    ignore_sigpipe,
    is_open,
    open_dev_null,
)
from monk.streams import stderr


def reopen_closed_streams():
    """Opens `/dev/null`, for reading and writing, on each standard
    descriptor that is closed. open takes the lowest free descriptor, so
    each lands on the one that was closed."""
    for fd in range(3):
        if not is_open(fd):
            _ = open_dev_null()


def status_of(raw: List[List[Byte]]) -> Int:
    """Runs monk on the arguments `raw` and returns its exit status."""
    var args = List[String]()
    for a in raw:
        if utf8_valid_up_to(a) != len(a):
            var err = stderr()
            _ = err.write(
                String(
                    "monk: argument ",
                    os_debug(a),
                    " is not UTF-8\n\n",
                    USAGE,
                    "\n",
                )
            )
            return 2
        args.append(String(from_utf8_lossy=a))
    return run(args)


def main():
    """Runs monk and exits with its status."""
    exit_two_on_panic()
    reopen_closed_streams()
    ignore_sigpipe()
    var status = status_of(raw_args())
    exit(status)
