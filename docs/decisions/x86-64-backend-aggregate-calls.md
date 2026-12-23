# Current decisions: the x86-64 backend, calls that pass aggregates

This page says what holds today for how the x86-64 backend's calls pass
`byval` and `sret` aggregates (#53, ADR-2026-11-09-1550): between monk
functions, to and from C, through variadic calls and in builds that track
provenance. It continues the classification and placement in
[x86-64-backend-abi.md](x86-64-backend-abi.md#aggregates). It is the
record: when this page and an ADR disagree, the page wins, and the ADR is
fixed or deleted (ADR-2026-11-09-1610).

## Monk functions, C and variadic calls

Between monk functions (stage 6), a caller loads a `byval` aggregate's
eightbytes through its pointer, reading no byte past its size, or copies
it whole onto the stack; a stack area aligned past 16 bytes realigns
`%rsp` and restores it from a frame slot. The callee's copy is the
caller's stack copy, or 16 bytes of its own frame where its prologue
stores the registers. The caller makes an `sret` result's memory as an
`alloca` does, before the arguments, since it lives until the caller
returns (#53, Q1 A); the callee's `ret` reads its pointer's aggregate
into the result registers or copies it into that memory. A tail call
builds aggregate stack arguments below `%rsp` before it moves them up,
since a source may be the caller's own copy, and needs the caller's
`sret` convention. Calls to and from C functions (stage 7) pass them the
same way, callbacks included.

A call to a variadic declaration that marks an extra operand
`byval(i, @L)` (stage 7b) passes that operand as a `byval` parameter of
the layout `@L`, so C's `va_arg` reads it as the structure
(`Callee.at_site` in `lower/callee.mojo`). `%al` counts the SSE registers
that the call's aggregates take, as it does a variadic `sret` call's. The
backend refuses a marker on a fixed operand, on a call to a declaration
that is not variadic or to a definition, or one that names no layout, as
validation does (`tests/mojo/test_x86_64_it_byvalue_va.mojo`). A scripted
build names the stub of such a call by its extra types with the marked
ones as `ptr byval(@L)`.

## Builds that track provenance

A build that tracks provenance (stage 8) copies them as the spec does
(`lower/provenance.mojo`): a `byval` copy reads its source's pointer
fragments, the callee's `ret` fills the caller's `sret` slot before its
frame is left, and a tail hop keeps the slot. The run's first function's
slot lives for the whole run. A scripted build's world stubs take and
give aggregates as C does through the call's packet, so a scripted
build passes an aggregate to C only when it tracks provenance
(`scripts/harness/world_aggregates.py`). A `call_indirect` that may pick
a declaration whose address the module takes, and that passes an
aggregate, compares the pointer with that declaration's stub and calls it
by the declaration's markers, as koan-ref copies by the picked callee's
(`picked_call` in `lower/call.mojo`).
