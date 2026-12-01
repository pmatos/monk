"""`monk-x86-64`: monk's naive x86-64 backend for Linux, the port of funk's
crate `funk-x86-64` (ADR-2026-10-30-1228).

`program.compile` lowers a valid module to two assembly files in GNU
`as`'s AT&T syntax (`docs/decisions/x86-64-backend.md#assembly-and-linking`):
the module's functions, and the entry point of an executable that runs one
function from the command line and prints its results. Each op family's
lowering lives in a file of its own in `lower/`.
"""
