# Current decisions: the x86-64 backend, proper tail calls

This page says what holds today for the proper tail calls `tail_call` and
`tail_call_indirect` in the x86-64 backend (#54, ADR-2026-11-09-1553). It
continues [x86-64-backend.md](x86-64-backend.md) and the function ABI in
[x86-64-backend-abi.md](x86-64-backend-abi.md). It is the record: when this
page and an ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610).

A proper tail call, `tail_call @f` or `tail_call_indirect params(...) %p`,
reuses the caller's frame. Its arguments take the registers, and its stack
eightbytes are written into the area above `%rbp` that the caller's own
caller reserved, rather than pushed. The caller's prologue has already
copied those arguments into its slots, so the area is dead. Then `leave`
drops the caller's frame, and a `jmp` enters the callee with the caller's
return address still on the stack: the callee returns to the caller's
caller, and the saved `%rbp` chain skips the caller. Nothing is pushed, so
a chain of tail calls keeps one frame.

When the caller's results go in memory, it forwards the address of its own
result area, which it received first, as the callee's first argument. A
fixed callee marked `sext` or `zext` receives the same extension as an
ordinary call. The indirect form loads its pointer into `%r11`, which
carries no argument, after the fit check below and before the frame goes,
and jumps through it. Its targets are functions of the module, which read
only the low bits of an argument, so the site applies no extension.

The callee's stack arguments must fit the caller's incoming area, padded to
16 bytes; validation rejects a tail call that needs more
(ADR-2026-11-09-1553). Lowering checks the same condition before it writes
any code, since writing past the area would corrupt the caller's caller's
frame. `abi.forward` places the arguments, and `abi.placed` is the one
layout that calls and tail calls read. The stack figure counts a tail edge
as replacing the frame
([x86-64-backend-executable.md](x86-64-backend-executable.md#the-figure)).

Rejected: placing the arguments with the call emitter's pushes, which would
grow the stack below the old frame and leave `%rsp` to be restored after a
return that never comes; and a second copy of the placement layout for tail
calls, since `abi.placed` is what both read.
