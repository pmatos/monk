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
(spec-site.md). These are per step and per waiting caller. The bound across
a whole run under one call that is not a tail call is proved for a chain of
tail calls: `Machine.ChainReaches` follows the machine's actual steps from a
chain state and stops before the first pause that returns, the return being
the independently defined event `Machine.Pause.PopIn` (a `.ret` state with a
caller waiting, the returned values' types, and bound results, reached by the
pause's recursion). The stack is not a premise of the relation:
`Machine.chainReaches_stack` derives from `pauseWith_keepsChain` that every
state the relation reaches has the stack the run started with. Without the
cut the statement is false, not merely unproved: a pause from a chain state
can return and stop in its caller's code with that caller's stack. The
world-driven machine keeps the same bound through a selected operation
(`ScriptChain`, `scriptChain_stack`); it does not follow a declaration's
answer, because a chain makes no call that is not a tail call before its
return. The callback machine's flattened space of running callers and
suspended invocations is `ws` followed by the parked frames,
`callbackChain_stack` deriving the program's stack and
`callbackChain_space` the flat space (`CallbackChain`: #222).

What is built: the interpreter's rule, `koan-ref`'s machine and these
proofs, run on a test dialect in `lean/KoanTest`. The core's `tail_call
@g` and `tail_call_indirect params(t*) %p` are built too, in the spec and
in `monk_ir`, with the verifier's first rule: a direct tail call names a
function of the module whose parameter types are its operand types and
whose result types are the caller's. An indirect one has no rule; its pick
admits only such a function, and any other target is UB. Their effects are
control, with may-UB for the indirect form. The corpus runs them on
`koan-ref` alone, in `tail-call.koan`, 100,000 calls deep included. What
is still design: the verifier's rules on stack allocations and on the
calling convention, and the backends' lowering and the corpus's native
check (#54). A bound on a run past the chain's return into its callers'
code is not proved, outside #222's acceptance criteria (#222).

The human placed proper tail calls (#42) in M1 as an explicit marker on
2026-11-09, on pmatos/funk#204, accepted this design the same day, and confirmed it on
2026-11-11, on #42. Rejected: every call in tail position is proper, as in
Scheme. Some cannot reuse the frame under System V, so the promise would fail
silently or force an expensive convention on every call.
