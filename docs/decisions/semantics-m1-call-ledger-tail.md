# Current decisions: semantics, the ledger of a tail call's frame

This page continues
[semantics-m1-call-ledger.md](semantics-m1-call-ledger.md) with the run
theorems that #53's stage 3b changes: how a tail call runs its callee's
frame and the call hooks, and which interim hypotheses the tail theorems
keep. It is the record: when this page and an ADR disagree, the page wins,
and the ADR is fixed or deleted (ADR-2026-11-09-1610).

## A tail call keeps its callee's frame

The human ruled on #260 on 2026-12-09, option (b): each tail hop runs only
its callee's `enterArg`; the call that began the chain of tail calls makes
the result slots and runs `leaveResult` once, in the final frame, and then
leaves it. Rejected: option (a), a tail call that runs all three places
and a black box with a second statement of its tail run, which needs a new
field on every black box and still frees a hop's slot at the next frame
swap, before its `leaveResult`.

3b lands in two PRs. The first changes the frame: `MonadFrame.tail x` runs
`x` from the memories with the caller's frame left and a fresh one entered,
and the callee keeps that frame (`MemoryState.lean`, `TraceWorld.lean`,
`ScriptTree.lean`); it no longer leaves the callee's frame and enters an
empty one on each return. The enclosing call's `inFrame` leaves the final
frame. `Memories.exit_enter_frames_length` still gives a chain the depth of
the call that began it ([semantics-m1-tail-calls.md](semantics-m1-tail-calls.md)).
The second runs `enterArg` at each hop (`Func.tailBody`).

## The tail theorems keep their interim hypotheses

The human ruled with option (b) that the tail refinement theorems keep
their hypothesis that the hooks are the defaults, or that every call names
the same function in both modules (marked (e) in the ledger). 3b removes
none of the entries the ledger lists under it. #293 tracks a black box's
statement of a tail run, which would remove them.

A black box speaks of whole calls, so of the memories after a call's frame
is left, while a tail call's callee now returns in its own frame. So the
inner theorems compare a run's final memories once the innermost frame is
left when the hooks are the defaults, and in full when every call names
the same function, where `leaveResult` reads them. Rejected: keeping a
full comparison, which a tail call of a black box cannot give. The
statements that start through `Func.callWith`, whose call leaves the final
frame, are unchanged: `Func.memRunsFrom_isRefinedBy_of_calls`,
`Func.memRuns_replaceBody_isRefinedBy_*`, `Func.traceRuns_*`,
`CallbackWorld.completed_refines` and the theorems built on them.

Restated by the first PR:

- With memory, over `MemTailCase M M' F`, which is `F = Memories.exit` with
  the default hooks or `F = id` with the same functions, and
  `MemAllowedOut F`, which compares memories after `F`:
  `Func.memOps_allowed`, `MemCallsRefined.callee_allowed`,
  `MemCallsRefined.tail_callee_allowed` (`MemoryCalleeAllowed.lean`),
  `Func.memOps_allowedBelow`, `MemCallsRefined.callee_allowedBelow`,
  `MemCallsRefined.tail_callee_allowedBelow` (`MemoryCalleeBelow.lean`,
  over `MemAllowedBelowOut F`). `Func.memCall_allowedOut` and
  `Func.memCall_allowedBelowOut` give a call from its body.
- `Func.memTail_eq_call` is replaced by `Func.memCall_eq_tail`: a call from
  the memories a tail call leaves is the tail call's callee, its frame then
  left. `MemAllowed.map_run` and `MemAllowedBelow.map_run` are removed.
  `Func.memTail_eq`, `Func.memTail_ub` and `Func.memTail_ret` no longer map
  the callee's returns.
- In the traced layer, over `TAllowedExit`, which compares traced states
  once the innermost frame is left (`TraceExitAllowed.lean`):
  `Func.traceOps_tAllowed`, `Func.traceOps_tAllowed_tail`,
  `TraceCallsRefined.callee_allowed`, `TCfg.Next.tAllowed`,
  `KoanTest.G0.traceOps_tAllowed` and `Func.traceCall_tAllowed`, which
  moves from `TraceBlackBox.lean`.
  `Func.traceTail_iff_call` and `TAllowed.tailOfCall` are replaced by
  `Func.traceTail_of_call` and `TAllowedExit.tailOfCall`.
- With callbacks, over `TAllowedExit`: `CallInteraction.Next.allowed`,
  `Keeps.advance`, `matchCaller`, `frameStep`, `entry_allowed`'s body
  hypothesis, `tail_allowed` and `CallbackWorld.program_allowed`.
  `CallInteraction.tail_iff_enter`, `enterEnd` and `enterEnd_notStuck` are
  replaced by `tail_enter` and `exitEnd`.
- `TraceEnd.Truncated.tail`, `.tailPicked`, `TraceEnd.Cut.tail` and
  `.tailPicked` no longer map the callee's end. `TraceEnd.addLeft_exitEnter`,
  `TraceEnd.Done.of_exitEnter` and `TraceEnd.Allows.exitEnter` are removed.
- In `KoanRef`, `Machine.kont_tail`, `scriptTail` and `kont_scriptTail` are
  removed: the machine already runs a tail callee in the frame it enters.

Restated by the second PR, which runs `enterArg` at each hop:

- `Func.runOps` starts a tail call's callee through `Func.tailBody`: in
  the frame that replaces its caller's, each argument becomes what the
  callee receives, and its body runs on them (`CallPlaces.lean`).
  `Func.tailOps` names that run of a module's function, and
  `Func.tailBody_default` and `Func.tailBody_defaults` give back the old
  tail call with the defaults. The set-monad lemmas of `CallPlaces.lean`
  move to `CallPlacesSet.lean`.
- `Func.memTail` and `Func.traceTail` take the call's arguments, not the
  callee's entry environment. `Func.memTail_iff` and `Func.traceTail_iff`
  split a tail call's run at its `enterArg`s; `Func.memTail_eq_default`,
  `Func.traceTail_iff_default`, `Func.traceTail_eq_default` and
  `Func.tailBody_traceRun_default` give it with the defaults.
  `Func.memTail_eq`, `Func.memTail_ub`, `Func.memTail_ret` and
  `Func.memTail_exhausted_iff` are replaced by `Func.memTail_ub_default`,
  `Func.memTail_ret_default` and `Func.memTail_notExhausted_of_ops`.
- New hypotheses: `HooksMonotone` on `CallsRefined.tailCallee_allowed`
  and `.tailCallee_allowedBelow`; `HooksStateMonotone` on
  `MemCallsRefined.tail_callee_allowed`, `.tail_callee_allowedBelow`,
  `Func.memOps_notExhausted_tail` and `Func.memTail_notExhausted_of_finite`,
  which also takes `HooksFinite`; `HooksTotal` on `Module.tail_hasPath`;
  `HooksHaveOutcome` on `Module.memTail_hasPath`; `HooksDefault` on
  `Func.traceTail_allowed` and the callbacks' `program_ret_pos`; and
  the places' signature hypotheses on `Func.memTail_ignoresMemory`. The
  same-functions case of each needs them, since the hop's `enterArg` now
  runs in both modules.
- `StepPath.tail`, `MemStepPath.tail`, `TStepPath.tail` and the callbacks'
  `Head.tail` and `tail_enter` are over the hop. Each relation that a run of
  ops keeps has a `tailBody` lemma in place of its `inTail` one:
  `Agrees`, `Ahead`, `LeavesAtMost`, `ExceptStepFinite`, `ReturnsTypes`,
  `MemReturnsTypes`, `NoStuck`, `HasPath`, `Script.Sound`, `FollowsMem`,
  `MonadMorphism` (`except_tailBody`), and the callbacks' `Tracks`, `Up`
  and `Cut`.
- `KoanRef`'s `tailAt_tail` asked for the defaults, as `callAt_call` did,
  until #53's stage 3d-3 ran the hooks in the machine; neither asks now.
