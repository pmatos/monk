# Current decisions: semantics, the ledger of the traced call hooks

This page continues
[semantics-m1-call-ledger.md](semantics-m1-call-ledger.md) with the run
theorems of the traced layer that #53's stage 3d-2 changes: what each now
asks of the call hooks in place of the defaults, and which still keep them.
It is the record: when this page and an ADR disagree, the page wins, and
the ADR is fixed or deleted (ADR-2026-11-09-1610).

## 3d-2 pairs two runs at each of a callee's entries

The traced proofs follow a call by pairing the callee's run at its entry
with the caller's frame. With the default hooks a call enters its callee in
one way, with no act. With other hooks, what a call does at the places of
its callee's signature may show acts, take paths and end in UB, so a call
has a set of entries (`Func.TEnters`, and `Func.TTailEnters` for a tail
call). 3d-2 pairs the two runs at each pair of entries, the source's
refined by the target's, and lands in two PRs: 3d-2a, the traced layer,
and 3d-2b, the moves of a run with callbacks.

### Done in 3d-2a: the traced layer

Each theorem below has lost `HooksDefault d (TraceM …)` or
`TraceHooksDefault d` and takes instead the laws of the hooks it uses. Each
law holds of the default hooks (`….of_default`), so the theorems about the
core and gpu keep their statements.

- Places that show nothing, `HooksSilent` (`TraceHooksSilent d` for a
  dialect): `Func.traceOps_silent`, `Func.traceCall_cut_ret`,
  `Func.traceOps_cut`, `Func.traceRuns_truncates`,
  `Func.traceRunsFrom_truncates`, `TCfg.Move.tStep`, `TCfg.Allows.lift`,
  `TBranchT.exhaustive`, `TBranchT.acts_eq`, `TBranchT.tShows`.
- Places that show no step, `HooksNoStep`: `Func.traceCall_retPaced`,
  `Func.traceCall_retPaced_le`, `Func.traceOps_retPaced`,
  `Func.traceOps_cut_tail`, `TCfg.Move.callHead`, and, with callbacks,
  `CallInteraction.Paced.callWith`, `CallInteraction.program_paced` and
  `CallInteraction.enter_paced`.
- Places with finitely many outcomes, `HooksStepFinite`
  (`TraceHooksFinite d`): `Func.traceOps_finite`,
  `Func.traceRuns_finitelyMany`, `Func.traceRunsFrom_finitelyMany`,
  `TCfg.moves_finite`, `TGood.move` and `TGood.branch` (with
  `HooksSilent`), `CallbackWorld.finite_rules`.
- Monotone places, `HooksTraceMonotone` (`TraceHooksMonotone d`):
  `Func.traceRun_allowed`, `Func.traceRuns_path_allowed`,
  `Func.traceRuns_exhausted_allowed`, `Func.traceRuns_ub_allowed`,
  `Func.traceRuns_ret_allowed`, `Func.traceRunsFrom_path_allowed`,
  `Func.traceCall_allowed`, `Func.traceTail_allowed`,
  `Func.traceOps_allowed`, `Func.traceCall_tAllowed`,
  `TraceCallsRefined.callee_allowed` (stage 4a dropped the fifth law,
  `HooksLeaveExit`, that these last two took; see below).
- All three, bundled as `TraceHooksLaws d`:
  `Func.traceRunsFrom_isRefinedBy_of_args`,
  `Module.replaceBody_traceCallsRefined`,
  `Func.traceRunsFrom_replaceBody_isRefinedBy_at`,
  `Func.traceRunsFrom_replaceBody_isRefinedBy`,
  `Func.traceRuns_replaceBody_isRefinedBy`;
  `Func.traceRuns_isRefinedBy_of_args` takes the three it uses.
- No hypothesis on the hooks at all: `Func.traceRuns_exhausted_iff`,
  `TCfg.exh_succ`, `TCfg.Move.ub`, `TCfg.exh_iff_traceFrom` (each now
  through the call's entries; the old form, with the default hooks, is
  `TCfg.exh_iff_traceFrom_default`), and, with callbacks, `Cut.callWith`,
  `CallInteraction.runOps_cut` and `CallInteraction.enter_cut`.

Where a tail call may reach a black box, a theorem also takes, until #293,
`HooksDefault d (TraceM …) ∨ ∀ x, M.func? x = M'.func? x` (for a dialect,
`TraceHooksDefault d ∨ …`): `Func.traceOps_tAllowed`,
`Func.traceOps_tAllowed_tail`, `TCfg.Follows.step`, `TCfg.Follows.allows`,
`Func.traceRunsFrom_tAllowed`, `Func.traceRunsFrom_ret_allowed`,
`Func.traceRunsFrom_ub_allowed`, `Func.traceRunsFrom_isRefinedBy_of_calls`,
`Func.traceRuns_calls_ret_allowed`, `Func.traceRuns_calls_ub_allowed`, and
the three `replaceBody` theorems above. A theorem on one module passes the
right side. `Func.traceTail_of_call` and `TAllowedExit.tailOfCall` keep
`HooksDefault` (#293), as does `TCfg.Allows.tailBox`'s default case.

Two definitions change. `TCfg.Guard`'s `enter` and `tail` clauses and
`Func.GuardedEntry` pair each of the source's entries with each of the
target's that it refines, so `Func.GuardedEntry`, `TCfg.Guard.always`,
`TCfg.Guard.of_always`, `TCfg.Guard.eq` and
`Func.GuardedEntry.replacementAlways` move to `TraceGuardInstances.lean`,
and `TCfg.Guard.eq` takes `EntersOnce` (calls enter their callees in one
way), which the default hooks give (`EntersOnce.of_default`).

The G0 restatements follow the generic theorems and keep
`TraceHooksDefault d`, passing `TraceHooksLaws.of_default` and the left
side of the #293 hypothesis.

### Done in 3d-2b: the moves of a run with callbacks

A run with callbacks follows a call the same way. Its theorems take the
laws of the marked run's hooks, `CallbackWorld.CallbackHooksLaws` (they
show nothing, are monotone, and give monotone results once the frame is
left; `CallbackHooksLaws.of_default`), and their finiteness through
`CallInteraction.Finite`, which `CallbackWorld.finite_rules` builds from
`TraceHooksFinite d`.

- A dispatch is a call's body whatever runs its ops: `Func.CallPath`,
  `Func.callBody_iff` and `Func.tailBody_iff` (`CallBodyPaths.lean`), their
  steps (`CallBodySteps.lean`) and allowances, `Func.callBody_tAllowed` and
  `Func.TEnters.allowedBody` (`CallBodyAllowed.lean`).
  `CallInteraction.enter_iff` moves to `CallbackEntry.lean` in this form;
  the old form is `enter_iff_default`.
- `CallInteraction.Entry`, and the new `TailEntry`, pair each of the
  source's entries with each of the target's that it refines, as
  `Func.GuardedEntry` does. `entry_allowed`, `tail_entry_allowed`,
  `CallbackWorld.EntryFor`, the new `TailEntryFor`, `CCfg.Guard.entry` and
  `CCfg.Guard.tailEntry` follow; `CCfg.Guard.entryFor` and `tailEntryFor`
  go. `CallbackWorld.Conditions.self`, `entry_self`, `tailEntry_self`,
  `completed_refines_self`, `Setting.self` and `diverges_refines_self` take
  `EntersOnce`.
- `CCfg.Move`'s `enter`, `tail` and `callback` go to the callee's ops
  through one of the call's entries, after its acts. The theorems on moves
  take `HooksNoStep` or `HooksSilent`: `CCfg.Move.tStep`,
  `CCfg.Move.silent`, `CallInteraction.program_silent`, `enter_ret_pos`,
  `enter_ret_inv`, `program_ret_le`, `enter_cut_ret`, `CCfg.good_move`,
  `CCfg.good_branch`, `CCfg.Allows.lift` and the chain above them.
- Fuel needs no hooks: `enter_up`, `CCfg.up`, `CCfg.Move.ub`,
  `Next.moves` and `CCfg.Answers.exchange` lose `HooksDefault`.
- `CallInteraction.frameStep`, `CallbackWorld.program_allowed`,
  `completed_refines`, `replaceBody_completed`, `replaceBody_refines`,
  `Setting` (new fields `hooks` and `h293`) and `Setting.ofConditions` take
  the laws. A diverging entry is followed from one of its entries, taken
  at unboundedly many budgets (`CallInteraction.enterExh_good`), so
  `Setting.allows` takes `TGood`.
- A black box speaks of a whole dispatch, so the source follows a call or
  callback into it by its dispatch (`BlackBoxes.allows_call`,
  `CCfg.Calls.allows`, `CallbackCallSteps.lean`).

Where a tail call may reach a black box, a theorem also takes, until #293,
`TraceHooksDefault d ∨ ∀ g, (∃ sym, src.func? sym = some g) → g = rename g`:
`Conditions.tailSite`, `program_allowed`, `completed_refines`,
`replaceBody_completed`, `replaceBody_refines`, `Conditions.stepTail` and
`Setting`. `tail_enter`, `tail_of_enter`, `CCfg.exh_iff_enter` and
`BlackBoxes.allows_box` keep `HooksDefault`. The core and gpu
`replaceBody_refines` pass the defaults; their `entry` hypothesis is the
new `Entry`.

### Stage 4a: results once the frame is left follow from monotone places

3d-2a asked a fifth law, `HooksLeaveExit`: what a call gives as results is
monotone from traced states compared only once the callee's frame is left.
The core's `sret` copy (stage 4) breaks it. The copy reads the callee's
frame before that frame is left, and a frame, left, no longer shows its
units (`Block.IsRefinedBy` does not compare a freed block's units), so two
states alike once the frame is left may copy different results.

The comparison once the frame is left arises only where a tail call reaches
a black box, and there the hooks are the default (#293). So
`TAllowedExit Q` now compares returns as they are, or once the frame is left
when `Q` holds (`TraceState.ExitRefined Q`), and the theorems pass
`Q := HooksDefault d (TraceM …)`. `HooksLeaveExit` is restated in that form
and follows from monotone places (`HooksTraceMonotone.leaveExit`), so it is
no longer a law: `TraceHooksLaws` keeps three (silent, finite, monotone),
`CallbackWorld.CallbackHooksLaws` two (silent, monotone), and
`TraceHooksLeaveExit` and `HooksLeaveExit.of_default` go.

Statements that change: `TAllowedExit` and the lemmas on it
(`of_someUB`, `of_step`, `after`, `mono`, `tailOfCall`), `HooksLeaveExit`,
`TraceHooksLaws`, `CallbackHooksLaws`, and each theorem that took
`HooksLeaveExit` or a `TAllowedExit` hypothesis: `Func.traceCall_tAllowed`,
`Func.traceTail_tAllowed`, `Func.callBody_tAllowed`,
`Func.tailBody_tAllowed`, `TraceCallsRefined.callee_allowed` and the
callback entries and tails above them.
