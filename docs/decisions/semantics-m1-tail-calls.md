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

In every module, ordinary calls included, a tail call keeps the machine's
stack of callers that wait, and only a call that is not a tail call pushes
onto it: a call pushes its caller and nothing else
(`Machine.pauseWith_call`), and a tail call, named or picked, runs its
callee with the callers that wait as they were (`Machine.pauseWith_tail`,
`Machine.pauseWith_tailPick`). So no tail call site ever waits, whatever
the fuel (`Machine.reaches_ordinary`, `Machine.pauseWith_ordinary`). These
theorems follow the machine without a world, which does not go on past an
external call or an operation that the world answers, and they count the
machine's stack, not `Memories.frames`. The spec document renders them in
the execution chapter's section "Frame depth and the space promise"
(spec-site.md). These are per step and per waiting caller: the bound across
a whole run under an ordinary call, the common case, is #222.

What is built: the interpreter's rule, `koan-ref`'s machine and these
proofs, run on a test dialect in `lean/KoanTest`. The core's `tail_call
@g` and `tail_call_indirect params(t*) %p` are built too, in the spec and
in `monk_ir`, with the verifier's first rule: a direct tail call names a
function of the module whose parameter types are its operand types and
whose result types are the caller's. An indirect one has no rule; its pick
admits only such a function, and any other target is UB. Their effects are
control, with may-UB for the indirect form. The x86-64 backend lowers
both forms by reusing the caller's frame: it places the arguments in the
registers and in the caller's incoming stack-argument area, forwards the
result area's address, and leaves before a jump
(`x86-64-backend-abi.md#proper-tail-calls`). Its stack figure counts a
tail edge as replacing the frame, and a native run of 10,000,000 tail
calls on an 8 MiB stack checks the promise, where the same recursion
through `call` and `ret` runs out of stack
(`tests/mojo/test_x86_64_it_tail_call.mojo`). The corpus runs
`tail-call.koan` natively too, 100,000 calls deep included. What is still
design: the verifier's rules on stack allocations and on the calling
convention (the backend checks the stack-argument fit before it writes
code), and a bound on the machine's waiting callers across a whole run in
every module, and in runs with a world (#222).

The human placed proper tail calls (#42) in M1 as an explicit marker on
2026-11-09, on pmatos/funk#204, accepted this design the same day, and confirmed it on
2026-11-11, on #42. Rejected: every call in tail position is proper, as in
Scheme. Some cannot reuse the frame under System V, so the promise would fail
silently or force an expensive convention on every call.
