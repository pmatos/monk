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
callee keeps that frame, and the call that began the chain leaves it, as
the human ruled on #260 on 2026-12-09
([semantics-m1-call-ledger-tail.md](semantics-m1-call-ledger-tail.md)). The
interpreter runs a tail call by it, at a call's steps. A
tail call names, or picks, only a function of the module, never a
declaration (human ruling of 2026-12-05 on #54, Q3 A). `koan-ref`'s machine runs a
tail call without a waiting caller, and the spec proves that in a module
whose calls are all tail calls no state it stops at has one, nor any
step between, whatever the fuel (`Machine.reaches_noCaller`, `lean/KoanRef/MachineSpace.lean`).
Rejected: a tail call as a call and a return, which grows the stack.

In every module, ordinary calls included, a tail call keeps the machine's
stack of callers that wait, and only a call that is not a tail call pushes
onto it: a call pushes one `Machine.Wait`, its caller with the call's result
slots, and nothing else (`Machine.pauseWith_call`, `Machine.pauseWith_slot`),
and a tail call, named or picked, runs its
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

## The verifier's rules

Every condition below has a decidable rule in the spec
(`lean/Koan/Core/TailCallRule.lean`) and the same rule in `monk_ir`
(`src/monk_ir/dialects/core/tail_call_rule.mojo`), so `koan-ref validate`
and `monk verify` agree. The human ruled each on 2026-12-05 on #54,
option A, and each rejected alternative is on
[ADR-2026-11-09-1553](../adrs/2026-11-09-1553-proper-tail-calls-are-explicit-terminators.md).

- **Result types.** A direct tail call names a function of the module whose
  parameter types are its operand types and whose result types are the
  caller's. Its text and the signature rule reject the rest.
- **Q1, stack allocations.** A function that has a tail call is rejected
  when a pointer derived from one of its own `alloca`s escapes. A pointer is
  derived through `ptradd`, `fieldAddr` and block arguments; it escapes as
  an operand of a call or a tail call, as the value a pointer store writes
  (`.store`, `.storePtr`, a volatile store), as the operand of `ptr_expose`,
  as an operand of `asm`, and as an operand of another dialect's op. The rule
  is local to the function and needs no run. Rejected: B, check only the tail
  call's direct arguments; C, reject any function with a tail call that
  allocates.
- **Q2, the calling convention.** Validation uses System V AMD64 on x86-64
  for every module, whatever its target header, and the spec states the
  classification: an `iN` of at most 64 bits and a pointer take one INTEGER
  eightbyte; `i65` to `i128` take two, together in registers or on the stack
  at a multiple of 16; a float of at most 64 bits takes one SSE eightbyte; an
  integer over 128 bits passes in memory in `ceil(N/64)` eightbytes; a float
  of 65 to 128 bits takes one SSE register, or 16 bytes at a multiple of 16 on
  the stack; a wider float passes in memory. The hidden result-area address
  counts first when the results take more than two eightbytes. The callee's
  stack bytes, padded to 16, are at most the caller's incoming ones. A direct
  callee must mark each result that the caller marks with the same `sext` or
  `zext`, since the callee returns directly to the caller's caller. Rejected:
  B, check only modules whose target header names x86-64.
- **Aggregates (#53).** Q2 A's classification covers the markers of #53
  too, as the x86-64 backend counts them (`lower/tail_call.mojo`): a
  `byval` parameter or argument counts as its aggregate, placed by the
  System V classes of its layout (`Koan.Core.TailCallAggregates`, ported as
  `monk_ir/dialects/core/tail_call_places.mojo`), and the hidden pointer
  counts first also when an `sret` aggregate comes back in memory, not when
  it comes back in registers. An aggregate on the stack aligns the area to
  its own alignment when that is above 16. The rule classifies only layouts
  of 8-bit units of core types, and rejects a tail call in a function whose
  marked layouts it cannot classify, as the backend cannot lower them. A
  direct tail call reads its callee's `byval` markers; an indirect one states
  none, so its stated types count as values (agent's choice, recorded on
  #53). Rejected: count a `byval` pointer as one INTEGER eightbyte, which
  accepts tail calls that the backend refuses.
- **Q3, the callee.** A direct tail call names a function of the module,
  never an external declaration; an indirect pick of a declaration is UB.
  Rejected: B, the same callees as `call`.

An indirect tail call states no result markers, so the validator cannot
compare them with the picked callee's: its pick does. `Module.tailCallable`,
the test that the pick of `tail_call_indirect` is given, asks that the
picked function mark each result that the caller marks, with the same
`sext` or `zext`, as `markersAgree` says for a direct callee, and a pick of
any other function is UB. The test is written for every dialect, so it
reads each marker through the dialect's `DialectCall.extMarker?`, which the
core gives as `Core.marker?` and which marks nothing by default (G0,
ADR-2026-11-03-0600). The human ruled so on 2026-12-09
([#248](https://github.com/pmatos/monk/issues/248), option C). A direct
tail call's callee is fixed, so validation settles its markers, and what
its run needs of the callee, `Module.tailTyped`, stays its types. The
x86-64 backend checks nothing at run time for a pick, since a mismatched
pick is UB. Rejected: A, reject an indirect tail call in a function whose
results are marked, which refuses every such pick of a function that does
mark them; B, leave the pick unchecked, which weakens the promise that
the caller's caller reads an extended result.

What is built: the interpreter's rule, `koan-ref`'s machine and these
proofs, run on a test dialect in `lean/KoanTest`. The core's `tail_call
@g` and `tail_call_indirect params(t*) %p` are built too, in the spec and
in `monk_ir`, with the rules above. Their effects are control, with
may-UB for the indirect form. The x86-64 backend lowers both forms by
reusing the caller's frame: it places the arguments in the registers and
in the caller's incoming stack-argument area, forwards the result area's
address, and leaves before a jump
([x86-64-backend-tail-calls.md](x86-64-backend-tail-calls.md)). Its stack
figure counts a tail edge as replacing the frame, and a native run of
10,000,000 tail calls on an 8 MiB stack checks the promise, where the same
recursion through `call` and `ret` runs out of stack
(`tests/mojo/test_x86_64_it_tail_call.mojo`). `tail-call-native.koan` runs
differentially in the corpus, 100,000 calls deep included, and
`tail-call.koan` stays interpreter-only for the must-accept cases the
backend cannot build.

The human placed proper tail calls (#42) in M1 as an explicit marker on
2026-11-09, on pmatos/funk#204, accepted this design the same day, and confirmed it on
2026-11-11, on #42. Rejected: every call in tail position is proper, as in
Scheme. Some cannot reuse the frame under System V, so the promise would fail
silently or force an expensive convention on every call.
