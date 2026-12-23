"""What the fuzz targets and the property tests check of a text (pmatos/funk#165,
docs/decisions/testing-and-harness-generated.md#fuzzing). The port of
funk's `fuzz.rs`."""

from std.os import abort, getenv

from monk_ir.ir.module import Module
from monk_ir.registry.registry import Registry
from monk_ir.text.parse import parse, parse_bytes
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify


def parse_round_trips(data: Span[Byte, _], reg: Registry) -> Optional[Module]:
    """Parses `data`, and returns the module if it parses, once it has
    checked that the module round-trips. An abort here is a bug."""
    var m: Module
    try:
        m = parse_bytes(data, reg)
    except:
        return None
    var printed = print_module(m)
    try:
        if parse(printed, reg) != m:
            abort(
                String(
                    "the printed module parses to another module:\n", printed
                )
            )
    except e:
        abort(String("the printed module does not parse: ", e, "\n", printed))
    return m^


def verifies_without_panic(data: Span[Byte, _], reg: Registry):
    """Parses `data` and verifies what parses. An abort here is a bug."""
    try:
        var m = parse_bytes(data, reg)
        _ = verify(m, reg)
    except:
        return


def abort_if_planted(data: Span[Byte, _]):
    """Aborts if `data` holds the bytes of the environment variable
    `MONK_FUZZ_PLANT`, when it is set and not empty, and does nothing
    otherwise. `scripts/check-fuzz.sh` plants an abort with it, to check
    that a crash still reaches AFL++ in persistent mode (pmatos/monk#119)."""
    var plant = getenv("MONK_FUZZ_PLANT")
    var p = plant.as_bytes()
    var n = len(p)
    if n == 0 or n > len(data):
        return
    for i in range(len(data) - n + 1):
        var j = 0
        while j < n and data[i + j] == p[j]:
            j += 1
        if j == n:
            abort("the planted abort of MONK_FUZZ_PLANT")
