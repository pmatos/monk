"""How a monk function looks from outside (ADR-2026-10-30-1232): the port
of funk's `abi.rs` and `abi/`. `abi` holds its symbol in the object file
and where its arguments arrive, `results` where its results go,
`layout` where each argument passes, aggregates by value included,
`aggregate` how an aggregate that passes by value is classified, and
`returned` where an aggregate result comes back, by the System V AMD64
calling convention.
"""
