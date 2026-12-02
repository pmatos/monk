"""What the fuzz targets and the property tests check of a text (pmatos/funk#165,
docs/decisions/testing-and-harness-generated.md#fuzzing). The port of
funk's `fuzz.rs`."""

from std.os import abort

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
