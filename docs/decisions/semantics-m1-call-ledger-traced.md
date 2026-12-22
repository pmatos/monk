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
  `Func.traceOps_allowed`; with results monotone once the frame is left,
  `HooksLeaveExit`, as well: `Func.traceCall_tAllowed`,
  `TraceCallsRefined.callee_allowed`.
- All four, bundled as `TraceHooksLaws d`:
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

### Left for 3d-2b: the moves of a run with callbacks

These keep `HooksDefault d (TraceM …)` until 3d-2b, before stage 4:
`CallInteraction.frameStep`, `CallInteraction.enter_iff`,
`CallInteraction.entry_allowed`, `CallbackWorld.program_allowed`,
`CallbackWorld.completed_refines`, `CallbackWorld.replaceBody_completed`,
`CallbackWorld.completed_refines_self`, `CallInteraction.enter_up`,
`CallInteraction.CCfg.up`, `CallInteraction.CCfg.Move.ub`, and with #293
as well `CallInteraction.tail_enter` and `CallInteraction.tail_allowed`.
