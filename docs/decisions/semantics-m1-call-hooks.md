# Current decisions: semantics, M1 call hooks

This page continues [semantics-interpreter.md](semantics-interpreter.md)
with what a call does at the places of its callee's signature: the hooks
that give `byval` and `sret` their meaning, and the ledger of the run
theorems whose statements they change. It is the record: when this page
and an ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610).

## What a call does at a signature's places

A dialect says what a call does at each place of its callee's signature, by
the place's type and attributes, through three operations of
`DialectDenote`, written once for every dialect, as the frame effect is. The
generic code never names an attribute (G0).

- `resultSlot` runs in the caller's frame before the callee's frame is
  entered, and gives the memory that the call fills for a result.
- `enterArg` runs in the callee's frame before its first op, and gives the
  argument that the callee receives.
- `leaveResult` runs in the callee's frame before it is left, and gives the
  call's result, given its slot.

Each keeps the type of its place, so the interpreter's type checks hold
after it with no new obligation. Each does nothing by default, so a dialect
that leaves them out keeps its runs. A sum routes each place to the side of
its type, and a lift routes `e`'s own types to `e`. Memory sees them through
`DialectDenote.liftState`, and `HooksLiftSetM` is the condition under which
a dialect's hooks touch no memory.

This is how `byval` and `sret` (ADR-2026-11-09-1550) get their meaning. The
human ruled on 2026-12-05, on #53:

- Q1 A: an `sret` result is copied, before the callee's frame is left, into a
  fresh allocation of the caller's frame made before the call, and the
  call's result points at it.
- Q2 A: an external call with a marked place runs in a frame of its own.
  The `byval` copies and the `sret` slot escape to the world as memory.
- Q3 A: an `sret` result is a function's only result.
- Q4 A: the meaning comes from this hook in the interpreter, and the
  statement changes it makes to the run theorems are listed in a ledger,
  below. Rejected: rewriting the markers into `alloca`, `memcpy` and a
  hidden parameter, which shifts fuel counts and allocation ids.

## Where the interpreter runs them

Every function that is not tail-called starts through one definition,
`Func.callWith` (`lean/Koan/Execution/CallPlaces.lean`): a fixed or picked
call, a callback that a world makes, and the run's first function. Once the
callee's entry block is found, `Func.callBody` runs `resultSlot` for each
result, then, in the callee's frame, `enterArg` for each argument, the
callee's body, and `leaveResult` for each result of a return. Lean makes
both irreducible, so each layer's run theorems reason about a call through
a lemma of their layer.

A slot is made in the frame where the call starts. The run's first function
and a callback have no caller's frame, so their slots live for the whole
run (`Memories.record` records nothing outside a frame). A tail call
skips the hooks until stage 3b.

#53 builds this in stages. Stage 3a added the operations with their routing
and lifting. Stages 3c-1 and 3c-2, which hold today, route every non-tail
call through `Func.callWith` and run the hooks there. Stage 3c-3 gives an
external call with a marked place a frame of its own. Stage 3b, which
follows #54's tail-call ops, lets a tail call's callee run them. The core's
copies come in stage 4.

The test dialect `KoanTest.PlaceDialect` has hooks that do arithmetic, and
its runs show that each non-tail call runs them. Every shipped dialect, the
core, gpu and their sums, keeps the defaults until 3b, 3d-1, 3d-2 and 3d-3
have merged.

## The obligations on the hooks

The generic theorems hold for every dialect whose hooks meet these, stated
next to the obligations on ops. Each holds of the defaults (`.of_default`).

- Progress: `HooksTotal` (in `LawfulDialectPoison`) and `MemHooksTotal` (in
  `LawfulDialectTotal`): each hook has an outcome.
- Refinement: `HooksMonotone` (in `LawfulDialectPoison`) and
  `MemHooksMonotone` (in `LawfulDialectMonotone`): refined inputs give
  refined outcomes, and a slot is made the same way.
- Finitely many outcomes: `HooksFinite`, a field of `OpsFinite`.
- Morphisms: `MonadMorphism.MapsDenote` gains `resultSlot`, `enterArg` and
  `leaveResult`; `MapsHooks` is the part a call needs.
- Relations between two layers: `HooksRelated` (`CallRelation.lean`) and
  its instances `HooksFollowMem`, `HooksStepFinite`, `HooksKeep`,
  `OpRules.hooks` and `Finite.hooks`.

## The ledger

Q4 A asks that every statement change be listed. A theorem in the first
list changes for good. A theorem in the others assumes for now that the
hooks are the defaults, `HooksDefault d m` at its layer: `HooksDefault d
SetM`, `HooksDefault d (StateT (Memories N u) SetM)` or `MemHooksDefault
d` with memory, `TraceHooksDefault d` or `HooksDefault d (TraceM (Step A)
σ)` in the traced layer. Its new form is its old form with that hypothesis;
(e) marks one that instead accepts `∀ s, M.func? s = M'.func? s`. The stage
named removes it, and the PR that closes #53 leaves none. Each shipped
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
  ops; `Func.memTail_ub` states the direction that is used.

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
  a call is no longer ops in a frame.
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

### Removed by 3b: a tail call does not run the hooks yet

- `Func.runOps_allowed` (e), `CallsRefined.tailCallee_allowed` (e),
  `Func.runOps_allowedBelow` (e), `CallsRefined.tailCallee_allowedBelow`
  (e), `Func.runs_isRefinedBy_of_calls` (e),
  `Func.runs_replaceBody_isRefinedBy`,
  `Func.runs_replaceBody_isRefinedBy_of_lawful`.
- `Func.memRuns_replaceBody_isRefinedBy_of_lawful`, `Func.memTail_eq_call`,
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
touch memory. 3d-1 lets `DialectEffects` state that.

- `Module.memOps_notUB`, `Module.memOps_clean`, `Module.summary_neverUB`,
  `Module.summary_noPoison`, `Module.summary_neverUB_from`,
  `Module.summary_noPoison_from`.
- `Func.memCall_ignoresMemory`, `Module.memOps_ignoresMemory`,
  `Func.memRunsFrom_ignoresMemory`, `Func.memRunsFrom_exhausted_iff`,
  `Func.memRunsFrom_boundedBy_of_finite`, `Func.memRunsFrom_ret_iff`,
  `Func.memRunsFrom_ub_iff`, `Func.memRunsFrom_exhausted_iff_memRuns`,
  `Func.memRunsFrom_isRefinedBy_of_memRuns`.
- With 3b as well: `Func.memRuns_replaceBody_isRefinedBy_of_finite`,
  `Func.memRuns_replaceBody_isRefinedBy_of_memRuns`,
  `Func.memRuns_replaceBody_isRefinedBy_of_opsFinite_memRuns`.

- The memory tests that read a run's shape keep the default hooks:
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
- With 3b as well: `Func.traceTail_iff_call`, `TAllowed.tailOfCall`,
  `Func.traceOps_tAllowed_tail`, `Func.traceOps_cut_tail`,
  `CallInteraction.tail_iff_enter`, `CallInteraction.tail_allowed`.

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

- `KoanRef.Machine.callAt_call`, `KoanRef.Machine.advance_tree`: gain
  `HooksDefault d m` at the machine's monad. The new
  `KoanRef.Machine.callWith_ok_default` states the default call.
- The run modes over the choice tree, which need it at `StateT (Memories N
  u) (ChoiceTree ε)`: `Machine.memoryWalker`, `Machine.run_tree`,
  `Machine.scriptedWith_eq`, `Machine.sampledWith_eq`,
  `Machine.exhaustiveWith_eq`, `Machine.scripted_eq`, `Machine.sampled_eq`,
  `Machine.exhaustive_eq`, `Machine.exhaustiveNaNWith_eq` and
  `Machine.exhaustiveNaN_eq`. The modes they state, `scriptedWith`,
  `sampledWith`, `exhaustiveWith`, `scripted`, `sampled`, `exhaustive`,
  `exhaustiveNaNWith` and `exhaustiveNaN`, take it as well.
- The scripted machine, which needs it at `ScriptMonad A N W ε u`:
  `Machine.Callback.pauseAt_eq`, `Machine.pause_scriptSem`,
  `Machine.scriptDrive_eq`, `Machine.Callback.pause_eq`,
  `Machine.scriptEntry_eq`, `Machine.Callback.ask_at`,
  `Machine.Callback.drive_eq` and `Machine.Callback.entry_eq`.

The command line's rules discharge it as instances: `Core.memTreeHooks`
and `Gpu.memTreeHooks` in the tree, and `Gpu.scriptHooks`,
`Gpu.Callback.scriptHooks` and `Gpu.asmScriptHooks` in the scripted
worlds. So the `@[csimp]` theorems of `KoanRef/Run.lean`,
`RunWorld.lean` and `RunWorldAsm.lean` keep their statements.

### The test dialects

The G0 tests in `lean/KoanTest/G0` restate a generic theorem over any
dialect, so they take its hypothesis and name the stage that removes it.
The test dialects with no marked place discharge theirs by an instance of
`HooksDefault` or by `.of_default`, and
`KoanTest.PlaceDialect`, whose hooks are not the defaults, is the one
dialect that does not meet them.
