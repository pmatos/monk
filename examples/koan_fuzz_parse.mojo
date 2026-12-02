"""The fuzz target `parse` (pmatos/monk#16,
docs/decisions/testing-and-harness-generated.md#fuzzing): parses the bytes of a file, and checks that what parses prints and parses
back to the same module.

The port of funk's fuzz target `fuzz/fuzz_targets/parse.rs`. AFL++ runs it in
QEMU mode, with `@@` for the file it writes, since Mojo code cannot be
instrumented when it is compiled. A failed check aborts, and the signal is
what AFL++ counts as a crash, so this program does not set monk's
`exit_two_on_panic`. `scripts/check-fuzz.sh` builds it with
`scripts/build-monk.sh --example koan_fuzz_parse OUTPUT`.

Usage: `koan_fuzz_parse INPUT`
"""

from monk_ir.dialects.in_tree import in_tree
from monk_ir.fuzz import parse_round_trips

from monk.streams import read_file

from files import args, fail

comptime USAGE = "usage: koan_fuzz_parse INPUT"


def run(argv: List[String]) raises:
    """Checks the bytes of the file `argv[0]`, or raises the message of
    what keeps it from reading them."""
    if len(argv) != 1:
        raise Error(USAGE)
    var data: List[Byte]
    try:
        data = read_file(argv[0])
    except e:
        raise Error(String("cannot read ", argv[0], ": ", e))
    _ = parse_round_trips(Span(data), in_tree())


def main():
    try:
        run(args())
    except e:
        fail("koan_fuzz_parse", String(e))
