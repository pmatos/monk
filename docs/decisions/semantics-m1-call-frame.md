# Current decisions: semantics, the frame of a marked external call

This page continues
[semantics-m1-call-hooks.md](semantics-m1-call-hooks.md) with what a call to
an external declaration with a marked place does at the world (#53, stage
3c-3). It is the record: when this page and an ADR disagree, the page wins,
and the ADR is fixed or deleted (ADR-2026-11-09-1610).

Stage 3c-3 gives a call to an external declaration with a marked place a
frame of its own, as the human ruled on 2026-12-05 on #53 (Q2 A). The frame
is selected by the declaration's `marked` flag in the interpreter itself:
the `.interact` branch of `Func.runOps`
(`lean/Koan/Execution/Interpreter.lean`) and `CallInteraction.dispatch`
(`lean/Koan/Execution/CallbackDispatches.lean`) call
`CallInteraction.interactCall` (`lean/Koan/Execution/ExternalCallPlaces.lean:103`). It
asks the module for the declaration that accepts the call
(`Module.externOf?`), and when that declaration is marked,
`Func.extCallAwait` runs

* the results' slots in the caller's frame (`resultSlot`);
* in the call's frame, the arguments the declaration receives
  (`enterArg`), the world's answer for the result types whose slots are none
  (`requestedResults`), and the call's results (`leaveResult`, on the
  `fillSlots` values). The world is handed the slots first and then those
  arguments (`hiddenSlots`, stage 5), so an `sret` slot escapes to it as C
  passes its hidden pointer first, and the world fills it by its actions
  (Q2 A);
* and leaves the frame, which frees the copies and the slot.

An unmarked declaration is the world's rule itself, with no frame
(`Func.extCallAwait_unmarked`), so every call that carries no marker keeps
its run and its traces. The same dispatch is what a production
`.ofResponses` protocol reaches and what `CallbackDispatches.dispatch`
mirrors, so a marked declaration is framed in the ordinary run, not by a
test-only protocol. The test `KoanTest.ExternalCallFrame` uses that
ordinary entry (`.ofResponses`); it fails if production stops framing,
because the world would then see the raw argument and the raw result types.

## The ledger of this stage

The interpreter's dispatch is shared by every interaction, so the run
theorems below are stated for modules in which no declaration carries a
marker. This is an honest interim hypothesis, not a claim about a module:
`Module.Unmarked M` says no external declaration of `M` has a marked place
(`lean/Koan/Execution/ExtCall.lean`). Validation accepts `byval`/`sret`
declarations since stage 4, so these theorems cover only the modules
without one. Stage 5 removes the hypothesis from the reference machine's
theorems (below); the interpreter's callback theorems keep it until #353.

The theorems restated with `Module.Unmarked`, and the lemma
`CallInteraction.interactCall_unmarked` that rewrites the dispatcher to the
world's rule under it:

* `CallInteraction.runOps_up`, `dispatch_up`, `resume_up`, `enter_up`,
  `CCfg.up` (`CallbackBudget.lean`, `CallbackDispatches.lean`,
  `CallbackMoves.lean`), and `CallbackMoves.dispatch_decl` and
  `CCfg.Move.ub` (`CallbackMoves.lean:31,150`);
* `CallInteraction.runOpsRespond`, `runRespond` (`CallbackSound.lean`);
* `CallInteraction.runOps_finite`, `run_finite`, `observedRuns_finite`
  (`CallbackFinite.lean`); `runOps_tracks` (`CallbackRecording.lean`);
  `projects_run`, `projects_marked`, `observed_projects`
  (`CallbackObservation.lean`);
* `runOps_cut`, `enter_cut` (`CallbackCut.lean`), `CCfg.Move.tStep`,
  `program_paced` and `enter_paced` (`CallbackPace.lean`,
  `CallbackSteps.lean`), and `CCfg.exh_succ` (`CallbackFirst.lean:108`);
* `Next.allowed`, `Keeps.advance`, `matchCaller`, `frameStep`,
  `Conditions.site`, `enterBody_up`, `program_allowed`,
  `completed_refines`, `completed_refines_self`,
  `replaceBody_completed` (`CallbackControl.lean`, `CallbackSites.lean`,
  `CallbackContracts.lean`, `CallbackRequests.lean`,
  `CallbackCompleted.lean`, `CallbackSelf.lean`,
  `CallbackObservedEnds.lean`);
* `Script.Sound.run_sound` (`Gpu/CallbackRun.lean`), `Gpu.Callback.admitted`
  (`Gpu/CallbackRules.lean`), and the reference machine's
  `pause_eq` (`CallbackPause.lean`), `drive_eq`/`entry_eq`
  (`CallbackMachineProof.lean`), `RunWorld.entry_eq`/`entry_admitted`
  (`RunWorld.lean`).

The `CallInteraction.ofResponsesFramed` definition of the first attempt is
gone: the frame lives in the interpreter, so a separate protocol would
frame twice. `requestedResults`, `fillSlots`, `Func.extCallAwait` and
`Func.extCallAwait_unmarked` live in `ExternalCallPlaces.lean:42,51,62,88`,
next to `interactCall`; `CallPlaces.lean` is unchanged by this stage.

The atomic `DialectExtCall` path, the set and memory layers and the traced
step characterisations are unchanged; the core's traced rule takes the
frame in stage 4, and the reference machine in stage 5 (below).

The test dialect `KoanTest.PlaceFrame` runs a marked declaration through
the ordinary interpreter: a bumped argument reaches the world as `6`, a
slotted result is not asked of the world and gives `200` through
`leaveResult`, a callback runs inside the frame and still gives `200`, and
an unmarked declaration sees the raw argument and its result type.

## Stage 5: the reference machine

`koan-ref run --world` runs the same frame. `CallbackMachine.drive` finds
the marked declaration (`framedExtern?`), places the slots in the caller's
frame and the arguments in a frame of their own, and suspends with the
requested result types and the slots (`Suspended.framing`); the world's
final answer is checked against those types and leaves the frame through
`leaveResults`. `Response` takes the call's result types beside its
parameters. `CallbackPause.external_eq` proves the step equal to the
interpreter's `interactCall`, so `pause_eq`, `drive_eq` and the three
`entry_eq` (`CallbackMachineProof.lean`, `RunWorld.lean`,
`AsmCallbackRun.lean`) hold for every module and lose `Module.Unmarked`;
`entry_admitted` keeps it, since it goes through the interpreter's
callback theorems.

Two fixes to the spec's frame come with it. The world was handed the
mapped arguments only, so an `sret` slot never escaped and a world could
not fill it; `Func.extCallAwait` now hands it `hiddenSlots slots ++ args'`,
as Q2 A rules. And `CallbackWorld.noCallback` looked the promise up with
the requested result types, which a marked declaration does not declare,
so an `sret` declaration's `nocallback` was lost; it now matches the
declaration by name and operand types.
