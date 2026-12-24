"""The fuzz target `parse` (pmatos/monk#16,
docs/decisions/testing-and-harness-generated.md#fuzzing): parses the bytes of a file, and checks that what parses prints and parses
back to the same module.

The port of funk's fuzz target `fuzz/fuzz_targets/parse.rs`. AFL++ runs it in
QEMU mode, with `@@` for the file it writes, since Mojo code cannot be
instrumented when it is compiled. It runs in QEMU's persistent mode, which
calls `run` again for each input in one process (pmatos/monk#119). A failed
check aborts, and the signal is what AFL++ counts as a crash, so this
program does not set monk's `exit_two_on_panic`. `scripts/check-fuzz.sh`
builds it with
`scripts/build-monk.sh --example koan_fuzz_parse OUTPUT`.

Usage: `koan_fuzz_parse INPUT`
"""

from monk_ir.dialects.in_tree import in_tree
from monk_ir.fuzz import abort_if_planted, parse_round_trips

from monk.streams import read_file

from files import args, fail

comptime USAGE = "usage: koan_fuzz_parse INPUT"


@no_inline
def run(argv: List[String]) raises:
    """Checks the bytes of the file `argv[0]`, or raises the message of
    what keeps it from reading them.

    This is the body of AFL++'s persistent loop: `scripts/check-fuzz.sh`
    points `AFL_QEMU_PERSISTENT_ADDR` at it, and QEMU enters it again, with
    the registers of its first entry, each time it returns. So it keeps no
    state between inputs: it reads the file afresh, builds the registry
    afresh, and frees all it built before it returns. `@no_inline` keeps
    it a function of its own, whose symbol the script looks up."""
    if len(argv) != 1:
        raise Error(USAGE)
    var data: List[Byte]
    try:
        data = read_file(argv[0])
    except e:
        raise Error(String("cannot read ", argv[0], ": ", e))
    abort_if_planted(Span(data))
    _ = parse_round_trips(Span(data), in_tree())


def main():
    try:
        run(args())
    except e:
        fail("koan_fuzz_parse", String(e))
