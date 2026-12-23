# Current decisions: semantics, the ledger of the copies of a call

This page continues
[semantics-m1-call-ledger-traced.md](semantics-m1-call-ledger-traced.md)
from #53's stage 4c, which gives the core's `byval` and `sret` markers
their meaning: what each run theorem now asks of a call in place of the
defaults, and which statements change. It is the record: when this page
and an ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610).

## Stage 4c: the core's calls copy their aggregates

The core's semantics with memory now does at the places of a signature
what `byval(@L)` and `sret(@L)` say
([semantics-m1-call-hooks.md](semantics-m1-call-hooks.md)):
`memDenoteIn` sets `resultSlot := slotRule`, `enterArg := byvalRule` and
`leaveResult := sretRule` (`CallCopies.lean`), and a marked place declares
its effects (`Core.placeEffects`, `CallMarkers.lean`). So no shipped
dialect does the default everywhere any more: the core does it only at a
place with no marker of a copy, and gpu and every sum with the core as a
base inherit that.

Each theorem that asked the defaults now takes the laws the copies meet,
derived for every dialect from its rules with memory:

* with memory, the copies have an outcome, finitely many, and are monotone
  (`Core.memHooksTotal`, `Core.memHooksFinite`, `Core.memHooksMonotone`,
  `CallCopyLaws.lean`), are sound in the effects they declare
  (`Core.lawfulPlaces`) and ignore the memories at a place that declares
  none (`Core.placesIgnoreMemory`, `CallCopyPlaces.lean`);
* in the traced layer, the core's hooks are its rules with memory, lifted
  (`TraceHooksLift`, `Core.traceHooksLift`), and the traced laws follow
  from the laws with memory (`TraceHooksLaws.ofLift` and the other `.ofLift`
  forms of `TraceHooksLift.lean`, `CallbackHooksLaws.ofLift` of
  `CallbackHooksLift.lean`); `TraceM.mapActs_liftMem` moves there from
  `Sum/Trace.lean`;
* the copies have one outcome from given memories
  (`Core.memHooksDeterminate`, `CallCopyOnce.lean`), so a core call enters
  its callee in one way (`Core.entersOnce`, by `EntersOnce.ofLift` of
  `TraceEntersOnce.lean`), as `TCfg.Guard.eq` asks;
* a sum's laws follow from its sides' (`Dialect.sum.placesIgnoreMemory`,
  `.lawfulPlaces`, `.memHooksMonotone`, `.traceHooksLift`,
  `.hooksDefaultAt`, `Sum/HookLaws.lean`).

The interim tail hypothesis of stage 4b, the default at the places of the
functions that a tail chain into a black box runs, stays until #293, by the
human's ruling (b) on #260 of 2026-12-09. The core does the default at a
function none of whose places holds a marker of a copy (`Core.copyFree`,
`Core.memHooksDefaultOn`, `Core.traceHooksDefaultOn`, `CallUnmarked.lean`).
So, by the human's answer A to Q4 on #53, each statement change is listed
here:

* removed: `Core.memHooksDefault`, the instance `Core.traceHooksDefault`,
  `Core.memTreeHooks`, `Core.ordinary_memHooksDefault`,
  `Gpu.coreGpu_memHooksDefault`, `Gpu.ordinary_memHooksDefault`,
  `Gpu.memTreeHooks`, `Gpu.scriptHooks`, `Gpu.Callback.scriptHooks`,
  `Gpu.AsmCallback.scriptHooks` and `Gpu.asmScriptHooks`. The tree's and
  the scripted worlds' rules prove the hooks they run from the lift, and
  `memTreeFast` of `KoanRef/Run.lean` runs the copies, so its `@[csimp]`
  theorem keeps its statement;
* replaced: `Core.ordinary_memHooksMonotone`,
  `Core.ordinary_memHooksDefaultOn` and `Core.ordinary_placesIgnoreMemory`
  (`AsmOrdinaryRefine.lean`), and the same three of gpu
  (`Gpu/AsmQuietRuns.lean`); `Core.traceHooksLaws`,
  `Core.traceHooksDefaultOn`, `Gpu.traceHooksLift`, `Gpu.traceHooksLaws`
  and `Gpu.traceHooksDefaultOn`;
* gain `(hU : ∀ g' ∈ M.funcs, Core.copyFree g' = true)`: the four callee
  replacement theorems of `Core/MemoryCallRefine.lean`, the four of
  `Gpu/Runs.lean` (over `(M.nest t).funcs`), and the traced
  `trace_replaceBody_isRefinedBy_of_from` and `_world` of `Core/Trace.lean`
  and `Gpu/Trace.lean`;
* gain `(copies : ∀ g ∈ f :: M.funcs, Core.copyFree g = true)`: the
  callback replacement theorems of `Core/CallbackRefines.lean` and
  `Gpu/CallbackRefines.lean`;
* generalized: `Core.copyFree` to every dialect; `AsmOrdinaryFinite`'s
  `reachesNoMemory` asks `copyFree`.

The tests restate the same: `KoanTest/G0` takes the laws as hypotheses in
place of `MemHooksDefault` and `TraceHooksDefault`, and the core's guard
tests use `Core.entersOnce` and the default at their own unmarked
functions.

## Stage 4d: validation accepts the markers

Stage 4d makes the markers valid now that their copies have a meaning. No
run theorem changes its statement. The definitions that change:

* moved and widened: `Core.Ty.sigAttrsAllowed`, from `Core/Validation.lean`
  to `Core/SigAttrs.lean`. It now reads the table's layouts and the place,
  as `validSigAttrs` already passes them, and allows `byval(@L)` on a
  `ptr<N>` parameter and `sret(@L)` on a function's only result of type
  `ptr<N>`, for a layout `@L` of the table over memory `N` (#53's stage
  plan, Q3 A). The core's `DialectValidation` and
  `DecidableDialectValidation` instances and `Core.lawfulDialectText`
  follow; the text law's proof is `Core.Ty.sigAttrsAllowed_writable`;
* widened: `Core.calleeMarkersOk` (`Core/TailCallRule.lean`) asks that a
  direct tail call's callee return through `sret` exactly where the caller
  does, of the same layout (`Core.sretLayouts`), since the chain's first
  call copies the last callee's result (#260, option (b)).

`monk_ir` follows both rules (`dialects/core/markers.mojo`), and its
function summaries now join the place effects of each signature, as
`SymbolTable.funcOwn` does, through the new `TypeSpec.place_effects`.
