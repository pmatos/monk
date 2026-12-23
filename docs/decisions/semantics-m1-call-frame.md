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

The interpreter's dispatch is shared by every interaction, so this stage
stated its run theorems for modules in which no declaration carries a
marker, an interim hypothesis `Module.Unmarked`. Stage 5 removed it from
the reference machine's theorems (below), and #353 removed it, and the
definition with it, from the interpreter's callback theorems (the last
section).

The `CallInteraction.ofResponsesFramed` definition of the first attempt is
gone: the frame lives in the interpreter, so a separate protocol would
frame twice. `requestedResults`, `fillSlots`, `Func.extCallAwait` and
`Func.extCallAwait_unmarked` live in `ExternalCallPlaces.lean`, next to
`interactCall`; `CallPlaces.lean` is unchanged by this stage.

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
`entry_admitted` kept it until #353, since it goes through the
interpreter's callback theorems.

Two fixes to the spec's frame come with it. The world was handed the
mapped arguments only, so an `sret` slot never escaped and a world could
not fill it; `Func.extCallAwait` now hands it `hiddenSlots slots ++ args'`,
as Q2 A rules. And `CallbackWorld.noCallback` looked the promise up with
the requested result types, which a marked declaration does not declare,
so an `sret` declaration's `nocallback` was lost; it now matches the
declaration by name and operand types.

## #353: the callback theorems frame a marked call

The configurations of a run with callbacks (`CCfg`, `CallbackCfg.lean`)
gain `framed`: a marked declaration's call that waits on the world inside
its frame, keeping its caller. Its body is what is left of the call
(`framedCall`: the exchange, the results that leave the slots, and the
frame left, `CallbackFrameCall.lean`) and then the caller. The moves gain
`frame` (from a frame: the call's slots and entered arguments),
`frameFinish` (the world's answer leaves the slots and the frame),
`frameCallback` and `frameBack`; `request` now asks that the declaration
be unmarked. A first attempt that detached the frame into a configuration of
its own failed: the cut of a run at a smaller budget (`CCfg.exh_succ`) only
handles a caller that resumes from a function's return.

The single-run theorems (budgets, cuts, pace, half steps, finiteness,
branches, chains, answers) cover the new moves. `CallbackFrameRuns.lean`,
`CallbackFrameSteps.lean` and `CallbackListed.lean` hold the framed runs,
their steps and the finiteness of the world's callbacks. Every run theorem
that assumed `Module.Unmarked` drops it, `Gpu.Callback.run_sound`,
`Gpu.Callback.admitted` and `RunWorld.entry_admitted` included.

The replacement theorems compare two modules. `Setting` and
`completed_refines` replace the pair of `Unmarked` hypotheses with
`externs`: the two modules find the same declaration at every call, which
`Module.externOf?_replaceBody` gives for a replaced body. A marked call then
frames in both. `Conditions` gains `frames`: across a frame's entry, the
source has an entry with the same slots whose acts the target's refine and
whose phase the gate pairs with the target's. `Conditions.self` meets it
with the target's own entry. `Conditions.site` follows a marked call that
returns through `Func.extCallAwait_tAllowed` (`ExternalCallAllowed.lean`,
over the paths of `ExternalCallPaths.lean`), and the source follows a
target's framed call move by move (`Conditions.stepFrame`,
`Setting.stepFramed`, `CallbackFollowFramed.lean`).

## Stage 7b: a call marks an extra operand

A call to a variadic declaration may mark an extra operand
`byval(i, @L)` (the text of stage 7b-1). Its meaning is the declaration's at
the call: `Extern.atSite` (`lean/Koan/Syntax/FuncAttrs.lean`) gives the
declaration a parameter for each extra operand, with the call's attributes
for it, and `Module.externAt?` (`lean/Koan/Execution/ExtCall.lean`) finds
the declaration at the call. A dialect says how its calls mark their
arguments with `DialectCall.siteAttrs`, one list of attributes for each
argument (default none); the core's direct call gives operand `i` the
parameter's marker `[byval(@L)]` (`Core.siteMarks`). The interpreter hands
`siteAttrs` to `CallInteraction.interactCall`, which frames the call when
the declaration at the call is marked, so a marked extra operand is copied
into the call's frame exactly as a `byval` parameter is, and a call that
marks nothing keeps its run (`Extern.atSite_nil`). The generic code never
names `byval` (G0). Rejected: a second list of attributes beside the
declaration's in `Func.extCallAwait`, which would change every theorem
about the frame instead of only the lookup.

Validation (`Core.sitesAllowed`, `lean/Koan/Core/SigAttrs.lean`, and
`src/monk_ir/dialects/core/call.mojo`) admits a marker only at a call to a
declaration, on an extra operand of type `ptr<N>` with `@L` a layout of the
table over memory `N`, as a parameter's `byval(@L)`, with the markers in
ascending order of their operands. The callback theorems and the reference
machine (`KoanRef/CallbackMachine.lean`) read the declaration at the call;
their statements keep `externs`, the equality of `externOf?`, from which
`Module.externAt?_congr` gives the equality at every call. No headline pin
changes. `scripts/check-koan-ref-places.sh` checks that the world sees the
copy, not the caller's allocation, and that the frame frees it.
