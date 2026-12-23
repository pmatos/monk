"""Writes what the differential harness runs (pmatos/funk#165): for each
seed, `programs/program-SEED.koan` and its runs,
`programs/program-SEED.toml`, the module that calls the world,
`programs/program-SEED-world.koan`, with its runs, on about one seed in
four the module that passes aggregates by value to and from the world,
`programs/program-SEED-byvalue.koan`, with its runs, the module of inline
assembly blocks, `programs/program-SEED-asm.koan`, with its runs, and a
random text for `koan-ref fmt`, `texts/soup-SEED.koan`.

The port of funk's example `fir_programs`.

Usage: `koan_programs OUT_DIR FIRST COUNT [SEED...]`

The seeds are FIRST to FIRST + COUNT - 1, and each SEED.
"""

from monk_ir.generate.assembly import ASM_STREAM, assembly_program
from monk_ir.generate.program import program
from monk_ir.generate.rng import Rng
from monk_ir.generate.world import world_program
from monk_ir.generate.world_byvalue import world_byvalue_program
from monk_ir.generate.soup import random_bytes, token_soup
from monk_ir.text.printer import print_module

from files import args, fail, join, make_dir, parse_u64, write_file

comptime WORLD_STREAM: UInt64 = 0x9E3779B97F4A7C15
"""Mixed into a seed for the module that calls the world, so that its draws
do not repeat those of the seed's program or text."""

comptime BYVALUE_STREAM: UInt64 = 0xC2B2AE3D27D4EB4F
"""Mixed into a seed for the module that passes aggregates by value to and
from the world, so that its draws repeat none of the seed's other
modules'."""

comptime BYVALUE_ONE_IN: UInt64 = 4
"""The module that passes aggregates by value to the world is written for
about one seed in this many: each of its runs costs a native build, as a run
of the world module does, and the nightly's fresh-seed jobs have room for a
quarter as many more (#53's stage 8)."""


def seed(s: String) raises -> UInt64:
    """`s` as a seed, or raises why it is not one."""
    guard case .Some(n) = parse_u64(s) else:
        raise Error(String(s, " is not a seed"))
    return n


def write_seed(programs: String, texts: String, s: UInt64) raises:
    """Writes the program, the modules that call the world, their runs and
    the random text of the seed `s`."""
    var rng = Rng(s)
    var p = program(rng)
    var stem = join(programs, String("program-", s))
    write_file(stem + ".koan", print_module(p.module).as_bytes())
    write_file(stem + ".toml", p.sidecar().as_bytes())
    var world_rng = Rng(s ^ WORLD_STREAM)
    var world = world_program(world_rng)
    write_file(stem + "-world.koan", print_module(world.module).as_bytes())
    write_file(stem + "-world.toml", world.sidecar().as_bytes())
    var byvalue_rng = Rng(s ^ BYVALUE_STREAM)
    if byvalue_rng.one_in(BYVALUE_ONE_IN):
        var byvalue = world_byvalue_program(byvalue_rng)
        write_file(
            stem + "-byvalue.koan", print_module(byvalue.module).as_bytes()
        )
        write_file(stem + "-byvalue.toml", byvalue.sidecar().as_bytes())
    var asm_rng = Rng(s ^ ASM_STREAM)
    var assembly = assembly_program(asm_rng)
    write_file(stem + "-asm.koan", print_module(assembly.module).as_bytes())
    write_file(stem + "-asm.toml", assembly.sidecar().as_bytes())
    var soup_rng = Rng(s)
    var text: List[Byte]
    if soup_rng.one_in(2):
        text = List[Byte](token_soup(soup_rng).as_bytes())
    else:
        text = random_bytes(soup_rng)
    write_file(join(texts, String("soup-", s, ".koan")), Span(text))


def run(argv: List[String]) raises:
    """Writes the programs and texts, or raises the message of what stops
    it."""
    if len(argv) < 3:
        raise Error("usage: koan_programs OUT_DIR FIRST COUNT [SEED...]")
    var first = seed(argv[1])
    var count = seed(argv[2])
    var extra = List[UInt64]()
    for i in range(3, len(argv)):
        extra.append(seed(argv[i]))
    var programs = join(argv[0], "programs")
    var texts = join(argv[0], "texts")
    make_dir(programs)
    make_dir(texts)
    var end = first + count if count <= UInt64.max - first else UInt64.max
    var s = first
    while s < end:
        write_seed(programs, texts, s)
        s += 1
    for e in extra:
        write_seed(programs, texts, e)


def main():
    try:
        run(args())
    except e:
        fail("koan_programs", String(e))
