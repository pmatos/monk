# Current decisions: semantics, the ledger of the call hooks

This page continues
[semantics-m1-call-hooks.md](semantics-m1-call-hooks.md) with the ledger
Q4 A asks for: every run-theorem statement the call hooks change, and the
stage that removes each interim hypothesis. It is the record: when this
page and an ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610).

## The ledger

Q4 A asks that every statement change be listed. A theorem in the first
list changes for good. A theorem in the others assumes for now that the
hooks are the defaults, `HooksDefault d m` at its layer: `HooksDefault d
SetM`, `HooksDefault d (StateT (Memories N u) SetM)` or `MemHooksDefault
d` with memory, `TraceHooksDefault d` or `HooksDefault d (TraceM (Step A)
σ)` in the traced layer. Its new form is its old form with that hypothesis;
(e) marks one that instead accepts `∀ s, M.func? s = M'.func? s`. The stage
named removes it, and the PR that closes #53 leaves none but the tail
theorems, which keep it by the human's ruling on #260 of 2026-12-09
([semantics-m1-call-ledger-tail.md](semantics-m1-call-ledger-tail.md);
#293 tracks removing it). Each shipped
dialect discharges it: `Core.memHooksDefault`, `Gpu.memHooksDefault`,
`Dialect.sum.memHooksDefault`, `Gpu.coreGpu_memHooksDefault`, the
`ordinary_memHooksDefault` of the core and of gpu, `Core.traceHooksDefault`,
`Gpu.gpu_traceHooksDefault` and `Dialect.sum.traceHooksDefault`, so the
theorems about the core and gpu keep their statements.

### Removed or replaced outright

The base is `main` at `324cf45`; a file and line are the base's. This
stage (3c-2) removes the entries below; a `_default` rename carries a
`HooksDefault` hypothesis that 3d-1 removes.

- `Ahead.bindCall` (`MemoryMonotone.lean:89`): its frame-only statement is
  the case `run := fun _ _ _ => x` of `Ahead.bindCallWith`
  (`MemoryCallAhead.lean:137`), which now states the call through
  `Func.callWith`.
- `Func.callWith_setM_ok` (`CallPlaces.lean:118`): the set monad states the
  call with `Func.callBody_setM`, and the default one with
  `Func.callBody_setM_default`.
- `Env.scoped_entry` (`CallSteps.lean:162`): the entry environment is
  `Func.bindParams`, which the parameter hooks can change; `Func.holds_params`
  and `Env.scoped_params` are stated over it.
- `Func.memCall_eq`, `Func.memCall_ret`, `Func.memCall_ub`
  (`MemoryFrameRuns.lean:26,90,77`): the default statements are now
  `Func.memCall_eq_default`, `Func.memCall_ret_default` and
  `Func.memCall_ub_default`, under `HooksDefault d (StateT (Memories Mem
  unit) SetM)`; 3d-1 removes that hypothesis.
- `Func.memCall_exhausted_iff`, `Func.memCall_ub_of_memOps`
  (`MemoryFinite.lean:199,214`): both were consequences of `memCall_eq`,
  which says a call is the callee's ops in a frame. A call now has its own
  ways, `Func.MemCallPath` and `Func.memCall_iff`, with the `.exhausted` and
  `.ub` ones.
- `Func.memTail_ub_of_call` (`MemoryFiniteTail.lean:120`): the direction back
  through `memCall` has no user once `Func.memTail_eq` unfolds to the callee's
  ops; `Func.memTail_ub` states the direction that is used. Stage 3b's
  second PR replaced both
  ([the tail page](semantics-m1-call-ledger-tail.md)).

### Restated for good

- `Func.callWith_ok`, `Func.callWith_run`, `Func.callWith_bind_run`,
  `Func.callWith_bind_runFrom`, `Func.callWith_traceRun`,
  `Func.callWith_bind_traceRun`: old, the callee's body at its entry
  environment, `inFrame (run g genv body)`; new, `Func.callBody run g args
  body`. `Func.callWith_setM_ok` is removed.
- `Func.memCall`, `Func.traceCall`: old, over `genv`; new, over the
  arguments, `args : List (DVal d)`, through `Func.callOps`. So
  `Func.run_run`, `StepPath` and `BlackBox`'s call steps, `TCfg.Calls` and
  the traced call lemmas name `Func.callOps M n g args body`.
- `Ahead.callWith`, `Agrees.callWith`, `Script.Sound.callWith`,
  `FollowsMem.callWith`, `ExceptStepFinite.callWith`, `Tracks.callWith`,
  `CallInteraction.Up.callWith`: each gains the hook relation of its layer.
- `MonadMorphism.except_callWith(_entered)`: gains `MapsHooks`.
- `Func.progress`, `Func.progress_of_local`, `Func.progress_of_inModule`,
  `Module.calls_hasPath`, `CallsRefined.callee_allowed(Below)`,
  `Func.runs_args_isRefinedBy`: gain `HooksTotal d` or `HooksMonotone d`.
- `Func.holds_params`, `Env.scoped_params`: over `Func.bindParams`.
  `Env.scoped_entry` is removed.
- `Func.memCall_notExhausted_up`, `Func.memCall_left_le`,
  `Func.memCall_ahead`, `Func.memRunsFrom_enter`, `Func.memRunsFrom_run`,
  `Func.memCall_finitelyManyRets`: over the call's path, with its hooks.
  `Func.memCall_eq`, `_ret` and `_ub` become `_default`.

- `Func.callWith_bind` (`CallPlaces.lean:129-134`): the right side is
  `liftExcept (g.enter args) >>= fun p => Func.callBody run g args p.1 >>=
  k`, where it was `inFrame (run g p.2 p.1)`.
  `MonadMorphism.except_callWith_entered` (`ReachMorphism.lean:49`) gains
  `MapsHooks` and maps `run` over every `env`.
- The call steps name the call's arguments, `Func.callOps M n g args body`: in
  `BlackBox.lean`, `BlackBox.allowed`, `Func.call_cont`, `Func.run_inv`,
  `Func.runs_exh_inv`, `Func.runs_of_runOps`, `Func.runs_ret_inv` and
  `Func.runs_ub_inv`; in `MemoryBlackBox.lean`, `Func.memCall_cont`,
  `Func.memRunsFrom_run_cast`, `MemBlackBox.allowed` and
  `MemBlackBox.target_run`; in `MemoryMonotone.lean`, `Func.run_fromState`
  and `Func.run_of_enter`; in `TraceAhead.lean`, `Func.traceCall_up`; in
  `TraceArgs.lean`, `Func.traceRun_iff`; in `TraceBlackBox.lean`,
  `Func.traceFrom_ret_iff`, `Func.traceFrom_exhausted_iff`,
  `Func.traceFrom_ub_iff` and `TraceBlackBox.allowed`; in
  `TraceMoveCases.lean`, `TCfg.Calls.enter`; in `TraceMoveFinite.lean`,
  `TCfg.calls_finite`; and the test `old_returns`
  (`KoanTest/CoreExtCallReturn.lean:119`). `BlackBox.allowedBelow`
  (`RefineBudget.lean:80`) and `MemBlackBox.allowedBelow`
  (`MemoryRefineDown.lean:159`) follow them.
- `Func.memTail_exhausted_iff` (`MemoryFiniteTail.lean:32-35`): the right
  side is `Func.memOps` from `S.exit.enter`, where it was `Func.memCall … S.exit`;
  a call is no longer ops in a frame. Stage 3b's second PR replaced it by
  `Func.memTail_notExhausted_of_ops`
  ([the tail page](semantics-m1-call-ledger-tail.md)).
- The data that names a call's path carries the call's arguments: the
  constructors of `Func.StepPath` (`StepPath.lean:109`),
  `Func.MemStepPath` (`MemoryStepWays.lean`), `Func.TStepPath`
  (`TraceStepWays.lean`), `TCfg.Move` (`TraceMoves.lean:131`) and
  `TCfg.Next` (`TraceGuard.lean:106`) say `Func.callOps … args body` or
  `Func.traceCall … args body`. The structures that carry a layer's hook
  relation gain its field: `CallbackFinite.Finite`
  (`hooks : HooksStepFinite`), `CallbackRecording.Recording` (`HooksKeep`),
  `ScriptTreeRuns.OpRules` (`HooksRelated`) and
  `ReachMorphism.MapsReachable` (`MapsHooks`); the lawfulness classes gain
  their hook field: `LawfulDialectTotal` and `LawfulDialectMonotone`
  (`MemHooksTotal`, `MemHooksMonotone`), `LawfulDialectPoison`
  (`HooksTotal`, `HooksMonotone`).
- `Ahead.bindCallWith` (`MemoryCallAhead.lean:137`): the same theorem moved
  from `MemoryMonotone.lean:105`, where it already took `{g} {args}`, and
  now stated for `Func.callWith run g args`. This is a relocation, not a new
  statement; it covers the frame-only `Ahead.bindCall`
  (`MemoryMonotone.lean:89`), which it replaces.
- These gain the hook obligation of their layer, not an interim default:
  `HooksStateMonotone` on `Func.memCall_allowed` (`MemoryCallRefine.lean:38`),
  `Func.memCall_allowedBelow` (`MemoryRefineDown.lean:104`),
  `MemCallsRefined.callee_allowed` (`MemoryRefineUp.lean:87`),
  `MemCallsRefined.callee_allowedBelow` (`MemoryRefineDown.lean:232`),
  `Module.replaceBody_memCallsRefined` (`MemoryReplace.lean:65`) and
  `Func.memRunsFrom_args_isRefinedBy` (`MemoryRefineRuns.lean:150`);
  `HooksStateMonotone` and `HooksFinite` on
  `Func.memCall_notExhausted_of_finite` (`MemoryFiniteCall.lean:123`, moved
  from `MemoryFiniteTail.lean:38`); `HooksMonotone` on
  `CallsRefined.callee_allowedBelow` (`RefineBudget.lean:234`);
  `HooksHaveOutcome` on `Module.calls_memHasPath` (`MemoryHasPath.lean:74`);
  `MapsHooks` on `Func.run_map_of_no_reachable_op` (`ReachOp.lean:109`); and
  `HooksFollowMem` on `Func.runOps_followsMem` (`TraceMemPaths.lean:187`),
  `Func.run_followsMem` (`:218`) and
  `Func.traceObservable_of_internalMemEnd` (`:235`).

### Kept by 3b: a black box speaks of whole calls

Stage 3b runs a tail callee's `enterArg` and keeps its frame for the call
that began the chain. These keep their hypothesis, by the human's ruling on
#260, until a black box states its tail run (#293);
[semantics-m1-call-ledger-tail.md](semantics-m1-call-ledger-tail.md) lists
the inner theorems 3b restates.

- `Func.runOps_allowed` (e), `CallsRefined.tailCallee_allowed` (e),
  `Func.runOps_allowedBelow` (e), `CallsRefined.tailCallee_allowedBelow`
  (e), `Func.runs_isRefinedBy_of_calls` (e),
  `Func.runs_replaceBody_isRefinedBy`,
  `Func.runs_replaceBody_isRefinedBy_of_lawful`.
- `Func.memRuns_replaceBody_isRefinedBy_of_lawful`, `Func.memCall_eq_tail`,
  `Func.memOps_allowed` (e), `MemCallsRefined.tail_callee_allowed` (e),
  `Func.memOps_allowedBelow` (e),
  `MemCallsRefined.tail_callee_allowedBelow` (e),
  `Func.memRunsFrom_retUB_allowed` (e),
  `Func.memRunsFrom_isRefinedBy_of_calls` (e),
  `Func.memRunsFrom_replaceBody_isRefinedBy`,
  `Func.memRuns_replaceBody_isRefinedBy_of_bound`.
- `Func.memTail_notExhausted_of_finite` (e), `Func.memOps_notExhausted_tail`
  (e), `Func.memOps_notExhausted_of_finite` (e),
  `Func.memRunsFrom_isRefinedBy_of_opsFinite` (e),
  `Func.memRunsFrom_replaceBody_isRefinedBy_of_opsFinite`,
  `Func.memRuns_replaceBody_isRefinedBy_of_opsFinite`.
- The traced forms of two of them, for a dialect whose ops show no event:
  `Func.traceRuns_replaceBody_isRefinedBy_of_bound`,
  `Func.traceRuns_replaceBody_isRefinedBy_of_opsFinite`.

### Removed by 3d-1: a dialect cannot state a place's effects yet

The summaries and the theorems on functions that touch no memory read a
callee's ops alone, and a marked place's hook may be UB, give poison or
touch memory. 3d-1 lets `DialectEffects` state that, in
`DialectEffects.placeEffects`, joined by `Func.signatureEffects`; the
obligations are `LawfulDialectPlaces` and `PlacesIgnoreMemory`, with
`.of_hooksDefault` and `.of_memHooksDefault`. **Done in this stage**,
except where noted.

What stage 3d-1 (#288) added and restated, beside the theorems below:

- `DialectEffects.placeEffects`, `signatureEffectsOf` and
  `Func.signatureEffects`. `SymbolTable.funcOwn` now joins a function's
  signature effects with its ops' effects; `SymbolTable.Closed` gains a
  `places` obligation; `SymbolTable.ReachesNoMemory` requires a function's
  signature places to touch no memory too.
- The modules `Koan.Execution.PlaceEffects` (the class
  `LawfulDialectPlaces` with `neverUB` and `noPoison` and
  `.of_hooksDefault`/`.of_memHooksDefault`, the `signatureEffectsOf_head_*`
  lemmas, `SlotsClean`, and the empty-declaration lemmas),
  `Koan.Execution.PlaceRuns` (the place obligations at a whole signature:
  the `signatureEffects_*` projections, `NoUB.of_pure`/`NoUB.bind`, and the
  `_noUB`/`_clean` lemmas of `resultSlots`, `enterArgs` and
  `leaveResults`), and `Koan.Execution.PlaceCalls` (`PlacesIgnoreMemory`
  with `.of_memHooksDefault`, `IgnoresMemory.of_pure`/`.bind`, the
  `_ignoresMemory` lemmas of the three place hooks, `Ev.mapRet_eq_self`,
  and `Func.memCall_ignoresMemory`, `Func.memOps_returns`,
  `Func.memCall_ub_body`, `Func.memCall_ret_places`).
- `Koan.Execution.SummarySound` is split into
  `Koan.Execution.SummarySoundOps` and `Koan.Execution.SummarySound`. The
  moved helpers `Func.mem_allOps`, `Func.enter_ops`, `Operation.call?_of`,
  `Module.memOps_notUB` and `Module.memOps_clean` live in
  `SummarySoundOps`; `SummarySound` imports them for its four
  `Module.summary_*` theorems.

The theorems restated:

- `Module.memOps_notUB`, `Module.memOps_clean`, `Module.summary_neverUB`,
  `Module.summary_noPoison`, `Module.summary_neverUB_from`,
  `Module.summary_noPoison_from`: now take `(hp : LawfulDialectPlaces d N
  (unitsOf lay))` instead of `MemHooksDefault`/`HooksDefault`.
- `Func.memCall_ignoresMemory`, `Module.memOps_ignoresMemory`,
  `Func.memRunsFrom_ignoresMemory`, `Func.memRunsFrom_exhausted_iff`,
  `Func.memRunsFrom_boundedBy_of_finite`: now take `PlacesIgnoreMemory
  d Mem unit` instead of `HooksDefault`/`MemHooksDefault`.
- `Func.memRunsFrom_ret_iff`, `Func.memRunsFrom_ub_iff`,
  `Func.memRunsFrom_exhausted_iff_memRuns`,
  `Func.memRunsFrom_isRefinedBy_of_memRuns`: now take
  `PlacesIgnoreMemory d N (unitsOf lay)`.
- With 3b as well: `Func.memRuns_replaceBody_isRefinedBy_of_finite`,
  `Func.memRuns_replaceBody_isRefinedBy_of_memRuns`,
  `Func.memRuns_replaceBody_isRefinedBy_of_opsFinite_memRuns`. These
  still take `MemHooksDefault` next to the new `PlacesIgnoreMemory`, since
  they also follow `Func.memRuns_replaceBody_isRefinedBy` and the tail
  call's frame through the default hooks; 3b removes that hypothesis.

The memory tests that read a run's shape keep the default hooks:
`memRuns_of_ret` (`KoanTest/EquivSteps.lean:101`) and the G0
`memRuns_replaceBody_isRefinedBy` (`KoanTest/G0/MemoryRefine.lean:69`)
gain `MemHooksDefault d`; the G0 `memRunsFrom_args_isRefinedBy` (`:41`)
gains `HooksStateMonotone d`, with the generic theorem above.

### Removed by 3d-2: the traced theorems pair two runs at a callee's entry

The traced proofs follow a call by pairing the callee's run at its entry
environment with the caller's frame, and a hook between the two breaks the
pairing. 3d-2 pairs them through `Func.callBody`.

- `Func.traceRun_allowed`, `Func.traceRuns_path_allowed`,
  `Func.traceRuns_exhausted_allowed`, `Func.traceRuns_ub_allowed`,
  `Func.traceRuns_ret_allowed`, `Func.traceRunsFrom_tAllowed`,
  `Func.traceRunsFrom_ret_allowed`, `Func.traceRunsFrom_ub_allowed`,
  `Func.traceRunsFrom_path_allowed`, `Func.traceCall_tAllowed`,
  `Func.traceCall_allowed`, `Func.traceOps_tAllowed`,
  `Func.traceOps_allowed`, `TraceCallsRefined.callee_allowed`.
- `Func.traceRunsFrom_isRefinedBy_of_calls`,
  `Func.traceRunsFrom_isRefinedBy_of_args`,
  `Func.traceRuns_isRefinedBy_of_args`, `Func.traceRuns_calls_ret_allowed`,
  `Func.traceRuns_calls_ub_allowed`,
  `Module.replaceBody_traceCallsRefined`,
  `Func.traceRunsFrom_replaceBody_isRefinedBy_at`,
  `Func.traceRunsFrom_replaceBody_isRefinedBy`,
  `Func.traceRuns_replaceBody_isRefinedBy`.
- `Func.traceCall_retPaced`, `Func.traceCall_retPaced_le`,
  `Func.traceCall_cut_ret`, `Func.traceOps_retPaced`, `Func.traceOps_cut`,
  `Func.traceOps_silent`, `Func.traceOps_finite`,
  `Func.traceRuns_exhausted_iff`, `Func.traceRuns_truncates`,
  `Func.traceRuns_finitelyMany`, `Func.traceRunsFrom_truncates`,
  `Func.traceRunsFrom_finitelyMany`.
- `TCfg.Move.tStep`, `TCfg.Move.ub`, `TCfg.Move.callHead`,
  `TCfg.exh_succ`, `TCfg.moves_finite`, `TCfg.Allows.lift`,
  `TCfg.exh_iff_traceFrom`, `TCfg.Follows.step`, `TCfg.Follows.allows`,
  `TGood.move`, `TGood.branch`, `TBranchT.exhaustive`, `TBranchT.acts_eq`,
  `TBranchT.tShows`.
- `CallInteraction.frameStep`, `CallInteraction.enter_iff`,
  `CallInteraction.entry_allowed`, `CallbackWorld.program_allowed`,
  `CallbackWorld.completed_refines`, `CallbackWorld.finite_rules`,
  `CallbackWorld.replaceBody_completed`,
  `CallbackWorld.completed_refines_self`.
- The moves of a run with callbacks (#236): `CallInteraction.enter_up`,
  `CallInteraction.CCfg.up` and `CallInteraction.CCfg.Move.ub`.
- With #293 as well: `Func.traceTail_of_call`, `TAllowedExit.tailOfCall`,
  `Func.traceOps_tAllowed_tail`, `Func.traceOps_cut_tail`,
  `CallInteraction.tail_enter`, `CallInteraction.tail_allowed`.

- `traceRuns_replaceBody_isRefinedBy_of_traceFinite`
  (`KoanTest/G0/TraceCalleeDiverge.lean:91`) gains `TraceHooksDefault d`;
  the other G0 traced restatements follow the generic names above.
- The callback pacing and cut theorems that came with #243 keep the default
  hooks in the traced layer: `CallInteraction.Paced.callWith`,
  `CallInteraction.program_paced` and `CallInteraction.enter_paced`
  (`CallbackPace.lean`), and `Cut.callWith`, `CallInteraction.runOps_cut`
  and `CallInteraction.enter_cut` (`CallbackCut.lean`), gain
  `HooksDefault d (TraceM …)`. 3d-2 removes it, as it does for the theorems
  above.

### Removed by 3d-3: the reference machine does not run the hooks yet

The reference machine (`lean/KoanRef`) has its own call and return steps.
3d-3 (#53) makes it run the hooks: a call runs `resultSlots` in a state of
its own (`Cur.slot`), then pushes a `Machine.Wait` with the caller, the
result attributes and the slots, then runs `enterArgs` (`Cur.arg`) and
binds the callee's parameters. A return pops the `Wait` and runs
`leaveResults` (`Cur.leave`) before the caller resumes. A tail call runs
`enterArgs` only. The run's first function waits too, with no caller, so
its results leave through the hooks. **Done in this stage**: every
theorem below has lost `HooksDefault d m`.

- `KoanRef.Machine.callAt_call`, `KoanRef.Machine.advance_tree` and
  `KoanRef.Machine.tailAt_tail`; `Machine.callWith_ok_default` is now
  `Machine.callWith_ok_eq`, the call through the hooks.
- The run modes over the choice tree: `Machine.memoryWalker`,
  `Machine.run_tree`, `Machine.scriptedWith_eq`, `Machine.sampledWith_eq`,
  `Machine.exhaustiveWith_eq`, `Machine.scripted_eq`, `Machine.sampled_eq`,
  `Machine.exhaustive_eq`, `Machine.exhaustiveNaNWith_eq` and
  `Machine.exhaustiveNaN_eq`, and the modes they state, `scriptedWith`,
  `sampledWith`, `exhaustiveWith`, `scripted`, `sampled`, `exhaustive`,
  `exhaustiveNaNWith` and `exhaustiveNaN`.
- The scripted machine: `Machine.Callback.pauseAt_eq`,
  `Machine.pause_scriptSem`, `Machine.scriptDrive_eq`,
  `Machine.Callback.pause_eq`, `Machine.scriptEntry_eq`,
  `Machine.Callback.ask_at`, `Machine.Callback.drive_eq` and
  `Machine.Callback.entry_eq`. In their place, `Machine.QuietRules`
  gains `resultSlot`, `enterArg` and `leaveResult`: each hook's run in the
  script monad is its run in the memory monad, lifted, as an op's is.
  `Machine.Callback.ask_at` now takes the `QuietRules`.

The command line's rules still give `HooksDefault` as instances:
`Core.memTreeHooks` and `Gpu.memTreeHooks` in the tree, and
`Gpu.scriptHooks`, `Gpu.Callback.scriptHooks`, `Gpu.AsmCallback.scriptHooks`
and `Gpu.asmScriptHooks` in the scripted worlds. The machine no longer
needs them; each `QuietRules` that `RunWorld.lean` and
`AsmCallbackRun.lean` give proves the three new fields by `rfl`, so the
`@[csimp]` theorems of `KoanRef/Run.lean` and `RunWorld.lean` keep their
statements.

The stack of waiting callers is now a stack of `Machine.Wait`s, and the
space theorems count them: in a module whose calls are all tail calls, at
most the run's first function waits, with no caller (`Machine.Wait.Top`,
`Machine.reaches_noCaller`).

### The test dialects

The G0 tests in `lean/KoanTest/G0` restate a generic theorem over any
dialect, so they take its hypothesis and name the stage that removes it.
The test dialects with no marked place discharge theirs by an instance of
`HooksDefault` or by `.of_default`, and
`KoanTest.PlaceDialect`, whose hooks are not the defaults, is the one
dialect that does not meet them.
