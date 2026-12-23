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
run (`Memories.record` records nothing outside a frame). A tail call's
callee keeps the frame it enters, and the call that began the chain makes
the slots, runs `leaveResult` in the final frame and leaves it; a tail call
skips `enterArg` until stage 3b's second PR
([semantics-m1-call-ledger-tail.md](semantics-m1-call-ledger-tail.md)).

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

## A dialect states the effects at a signature's places (stage 3d-1)

The summaries and the theorems on functions that touch no memory read a
callee's ops alone, but a marked place's hook may be UB, give poison or
touch memory. So a dialect now states the effects of each place of a
signature as well (#53, stage 3d-1):

- `DialectEffects.placeEffects : List Attr → d.Ty → Effects Mem`, `{}` by
  default, in `OpEffects.lean`: the effects of making a result's slot,
  giving a parameter and leaving a result at that place. The default is
  what a dialect that states nothing declares, so every existing dialect
  keeps its summaries. The Mojo core declares `{}` at every place too
  (`src/monk_ir/summary.mojo`, `effects.mojo` unchanged).
- `signatureEffectsOf` and `Func.signatureEffects` in `Summary.lean`: the
  join of the places' effects over the parameter and result types, as
  `Func.signatureEffects_control` shows it cannot affect the summary's
  control answer. `SymbolTable.funcOwn` joins a function's signature
  effects with its ops' effects, so a function whose places may be UB,
  give poison or touch memory is not mistaken for a pure one.
- `LawfulDialectPlaces d Mem unit`, ambient like `OpsIgnoreMemory`: the
  hooks at a place that declares no effect are never UB (`neverUB`) and
  never give poison (`noPoison`). `.of_hooksDefault` proves it when the
  hooks do nothing, and `.of_memHooksDefault` at every naming of the
  memories when the call hooks are the defaults.
- `PlacesIgnoreMemory d Mem unit`: the hooks at a place that declares no
  memory effect keep the memories. `.of_memHooksDefault` proves it from
  the default call hooks, since a hook that does nothing does.

`PlaceRuns.lean` carries the obligations from one place to a whole
signature: `Func.signatureEffects_{result,param}_{mayUB,mayPoison,noMemory}`,
`SlotsClean`, and the `_noUB`/`_clean` lemmas of `resultSlots`,
`enterArgs` and `leaveResults`. `PlaceCalls.lean` carries them to a call,
in `Func.memCall_{ignoresMemory,ub_body,ret_places}`, over the place
decomposition of `Func.MemCallPath`.

The summary joins the places into `SymbolTable.funcOwn`, so
`SymbolTable.Closed` has a `places` obligation and
`SymbolTable.ReachesNoMemory` asks for a function's signature places
beside its ops. The ops' half of summary soundness is now
`Koan.Execution.SummarySoundOps`, with `Func.mem_allOps`,
`Func.enter_ops`, `Operation.call?_of`, `Module.memOps_notUB` and
`Module.memOps_clean`; `Koan.Execution.SummarySound` keeps the four
`Module.summary_*` theorems. Stage 3d-1 (#288) added the modules
`PlaceEffects`, `PlaceRuns` and `PlaceCalls`.

A lift declares `big`'s place effects at `big`'s types, in the lift's
memories, and `e`'s at `e`'s own (`KoanTest/LiftPlaces.lean`). Its hooks at
`big`'s types still do nothing, because a sum runs `big`'s hooks there and
reads only the extension's effects at the extension's own types; the
declared effects are a sound over-approximation of the lift's own hooks.
Rejected: `{}` at `big`'s types, which matches the lift's hooks but would
let the lift alone claim a pure place that `big` marks.

The ledger's stage 3d-1 entries now read: the six summary theorems and the
nine theorems on runs that touch no memory take the place obligations
instead of `HooksDefault`/`MemHooksDefault`; the three
`Func.memRuns_replaceBody_isRefinedBy_*` theorems that also need stage 3b
keep their default-hooks hypothesis next to the new one, since they still
follow the tail call's frame through the default hooks. Every shipped
dialect discharges the new obligations: the core from the laws of its
copies (`Core.lawfulPlaces`, `Core.placesIgnoreMemory`), gpu from its
`MemHooksDefault`, and a sum from its sides' (`Dialect.sum.lawfulPlaces`,
`Dialect.sum.placesIgnoreMemory`).

## A marked external call at the world

The frame of an external call with a marked place, how the interpreter
selects it, its scope, the run theorems restated with `Module.Unmarked` and
the interim hypothesis that stage 5 removes are on
[semantics-m1-call-frame.md](semantics-m1-call-frame.md).

## The ledger

The ledger of every statement change, with the stage that removes each
interim hypothesis and the base line it is measured against, is on
[semantics-m1-call-ledger.md](semantics-m1-call-ledger.md).
