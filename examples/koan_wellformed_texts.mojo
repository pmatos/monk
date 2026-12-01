"""Writes the texts that monk prints for the cross-language round trip over
well-formed modules (pmatos/funk#146): the first `COUNT` modules of
`generate.wellformed` that hold only core ops, which validation mostly
rejects. `koan-ref fmt` parses and reprints each one without validating
it, and the bytes must match (`scripts/check-koan-ref.sh round-trip`).

The port of funk's example `fir_wellformed_texts`.

Usage: `koan_wellformed_texts OUT_DIR [COUNT]`
"""

from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.modules import Dialects, module
from monk_ir.generate.wellformed.shaper import WELL_FORMED_MODULES
from monk_ir.text.printer import print_module

from files import args, fail, join, make_dir, parse_u64, say, write_file


def run(argv: List[String]) raises:
    """Writes the texts, or raises the message of what stops it."""
    if len(argv) == 0 or len(argv) > 2:
        raise Error("usage: koan_wellformed_texts OUT_DIR [COUNT]")
    var count = WELL_FORMED_MODULES
    if len(argv) == 2:
        guard case .Some(n) = parse_u64(argv[1]) else:
            raise Error(String("COUNT is a number, not ", argv[1]))
        count = n
    var out_dir = argv[0]
    make_dir(out_dir)
    for seed in range(count):
        var rng = Rng(seed)
        var m = module(rng, Dialects.CORE)
        var path = join(out_dir, String("wellformed-", seed, ".koan"))
        write_file(path, print_module(m).as_bytes())
    say(String("wrote ", count, " well-formed generated modules to ", out_dir))


def main():
    try:
        run(args())
    except e:
        fail("koan_wellformed_texts", String(e))
