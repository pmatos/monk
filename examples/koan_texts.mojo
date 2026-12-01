"""Writes the texts that monk prints for the cross-language round trip
(pmatos/funk#10): the printed form of every file of the shared corpus,
`tests/koan/`, the modules ported from LLVM's tests among them, and of the
first `COUNT` modules of the generator. The Lean side parses and reprints
each one, and the bytes must match (`scripts/check-koan-ref.sh
round-trip`). The corpus is read with the dialects that `monk` and
`koan-ref fmt` read: the core and `gpu` (ADR-2026-11-09-1545).

The port of funk's example `fir_texts`. `scripts/build-monk.sh --example
koan_texts OUTPUT` builds it, with the checkout's root as `MONK_ROOT`,
whose `tests/koan/` it reads, as funk's read its crate's directory.

Usage: `koan_texts OUT_DIR [COUNT]`
"""

from std.sys.defines import get_defined_string

from monk_ir.dialects.in_tree import in_tree
from monk_ir.generate.draw import ROUND_TRIP_MODULES
from monk_ir.generate.rng import Rng
from monk_ir.generate.valid import module
from monk_ir.registry.registry import Registry
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module

from files import (
    args,
    fail,
    file_name,
    has_extension,
    join,
    make_dir,
    parse_u64,
    read_dir,
    read_text,
    say,
    write_file,
)

comptime USAGE = "usage: koan_texts OUT_DIR [COUNT]"


def corpus(out_dir: String, dir: String, reg: Registry) raises -> Int:
    """Prints each `.koan` file of `tests/koan/DIR` into `out_dir`."""
    comptime root = get_defined_string["MONK_ROOT"]()
    var src = join(join(String(root), "tests/koan"), dir)
    var count = 0
    for path in read_dir(src):
        if not has_extension(path, "koan"):
            continue
        var text = read_text(path)
        try:
            var m = parse(text^, reg)
            var name = String(dir, "-", file_name(path))
            write_file(join(out_dir, name), print_module(m).as_bytes())
        except e:
            raise Error(String(path, ":", e))
        count += 1
    return count


def run(argv: List[String]) raises:
    """Writes the texts, or raises the message of what stops it."""
    if len(argv) == 0 or len(argv) > 2:
        raise Error(USAGE)
    var count = ROUND_TRIP_MODULES
    if len(argv) == 2:
        guard case .Some(n) = parse_u64(argv[1]) else:
            raise Error(String("COUNT is a number, not ", argv[1]))
        count = n
    var out_dir = argv[0]
    make_dir(out_dir)
    var reg = in_tree()
    var files = corpus(out_dir, "canonical", reg)
    files += corpus(out_dir, "noncanonical", reg)
    files += corpus(out_dir, "llvm", reg)
    for seed in range(count):
        var rng = Rng(seed)
        var name = String("generated-", seed, ".koan")
        write_file(join(out_dir, name), print_module(module(rng)).as_bytes())
    say(
        String(
            "wrote ",
            files,
            " corpus texts and ",
            count,
            " generated modules to ",
            out_dir,
        )
    )


def main():
    try:
        run(args())
    except e:
        fail("koan_texts", String(e))
