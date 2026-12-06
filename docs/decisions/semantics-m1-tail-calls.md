# Current decisions: semantics, M1 proper tail calls

This page continues [semantics-m1-design.md](semantics-m1-design.md) with
proper tail calls in M1: the terminator, the rules that the verifier
checks, and the space promise with its proofs. It is the record: when this
page and an ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610).

## Proper tail calls

A proper tail call is an explicit terminator, `tail_call @f args`, with an
indirect form. It ends a block, calls the callee and returns the callee's
results as the caller's own. Only marked calls are proper. A `call` followed by
`ret` is promised nothing (ADR-2026-11-09-1553).

The verifier rejects a tail call unless all of these hold
(ADR-2026-11-09-1553):

- The callee's result types equal the caller's.
- No stack allocation of the caller is passed to the callee or reachable from
  its arguments.
- The target's calling convention lets the callee reuse the caller's frame.
  Under System V on x86-64, the callee's stack arguments must fit in the
  caller's incoming stack-argument area.

The spec gives each run a frame depth, its first measure of space. Frame depth
is the number of calls that have not returned. A tail call replaces the caller's
frame instead of adding one, so a chain of tail calls keeps the depth of its
first caller. `koan-ref` and every backend keep this promise. A native run checks
it with deep tail recursion in the corpus. A tail call's effects are those of a
call, plus control. If the conditions or the promise meet a blocker in
implementation, ADR-2026-11-09-1553 and this page are edited in place.

In the spec, frame depth is the length of the memories' stack of frames
(`Memories.frames`). The frame effect has a tail form, `MonadFrame.tail`:
it leaves the caller's frame, freeing its stack allocations, and enters the
callee's, so the depth stays (`Memories.exit_enter_frames_length`). The
interpreter runs a tail call by it, at a call's steps. A
tail call names, or picks, only a function of the module, never a
declaration (human ruling of 2026-12-05 on #54, Q3 A). `koan-ref`'s machine runs a
tail call without a waiting caller, and the spec proves that in a module
whose calls are all tail calls no state it stops at has one, nor any
step between, whatever the fuel (`Machine.reaches_noCaller`, `lean/KoanRef/MachineSpace.lean`).
Rejected: a tail call as a call and a return, which grows the stack.

The promise holds in every module, ordinary calls included: each caller
that waits in a state the machine reaches made a call that is not a tail
call, whatever the fuel (`Machine.reaches_ordinary`). Each step between,
and each stop for the world or for an operation, keeps this
(`Machine.pauseWith_ordinary`). So the callers that wait are the pending
calls that are not tail calls, and a chain of tail calls adds none. The
spec document renders both promises, in the execution chapter's section
"Frame depth and the space promise" (spec-site.md). Rejected: proving only the module whose calls are all tail calls, which
says nothing of a tail loop under an ordinary call, the common case.

The human placed proper tail calls (#42) in M1 as an explicit marker on
2026-11-09, on pmatos/funk#204, accepted this design the same day, and confirmed it on
2026-11-11, on #42. Rejected: every call in tail position is proper, as in
Scheme. Some cannot reuse the frame under System V, so the promise would fail
silently or force an expensive convention on every call.
