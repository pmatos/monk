"""The generators of random modules and programs: the port of funk's
`generate.rs` and `generate/` (#12).

- `rng`: the random number generator, SplitMix64, as funk's `Rng`.
- `draw`, `body`, `define`, `defined`, `calls`, `blocks` and `valid`:
  random valid modules (funk's `generate.rs`, `blocks.rs` and
  `calls.rs`); `valid.module` is funk's `generate::module`.
- `bounded`, `planted`, `floats`, `runs` and `program`: the programs
  that the differential harness runs.
- `soup`: random texts for the parsers.
- `wellformed`: random well-formed modules that are not all valid.

Each generator is deterministic and draws as funk's does, so one seed gives
the same module or text as in funk.
"""
