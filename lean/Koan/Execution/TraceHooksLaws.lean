import Koan.Execution.TraceHooksDialect
import Koan.Execution.TraceFiniteRuns
import Koan.Execution.TraceExitAllowed

/-!
# What the traced refinement theorems ask of a dialect's hooks

The traced theorems that follow a target's run with a source's, through
calls, divergence included, ask four things of what a call does at the
places of a signature (#53), in the dialect's traced layer, wherever a run
names its memories (`TraceHooksLaws`):

* it shows nothing (`TraceHooksSilent`), so a call's entry and exit take no
  step of their own and show no act;
* it has finitely many outcomes (`TraceHooksFinite`), so a diverging
  target's run goes on through one of finitely many entries;
* it is monotone (`TraceHooksMonotone`), so the source's entry allows the
  target's;
* what it gives as a call's results is monotone once the callee's frame is
  left (`TraceHooksLeaveExit`), as a black box compares traced states.

A dialect whose hooks do the default satisfies all four
(`TraceHooksLaws.of_default`). Where a tail call reaches a black box, the
theorems keep the default hooks as an alternative hypothesis to there being
no black box, until a black box can speak of tail calls (#293).
-/

namespace Koan

open Memory

variable (d : Dialect) [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectTrace d] [TyRefinement d.Ty]

/-- What a call gives as its results is monotone once the callee's frame is
left, in the dialect's traced layer of marked traces, wherever a run names
its memories. -/
def TraceHooksLeaveExit : Prop :=
  ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
    (L : RunItems),
    letI := DialectTrace.stepAt (d := d) lay ρ L
    HooksLeaveExit (DialectTrace.Acts d) N (unitsOf lay) d

/-- What the traced refinement theorems ask of a dialect's hooks: they show
nothing, have finitely many outcomes, are monotone, and give results
monotone once the callee's frame is left. -/
structure TraceHooksLaws : Prop where
  silent : TraceHooksSilent d
  finite : TraceHooksFinite d
  monotone : TraceHooksMonotone d
  leaveExit : TraceHooksLeaveExit d

variable {d}

omit [DialectCall d] in
/-- Hooks that do the default in the traced layer give results as they are
in the traced layer of marked traces. -/
theorem TraceHooksLeaveExit.of_default [h : TraceHooksDefault d] : TraceHooksLeaveExit d :=
  fun lay ρ L =>
    letI := DialectTrace.stepAt (d := d) lay ρ L
    HooksLeaveExit.of_default (TraceHooksDefault.stepAt (h := h) lay ρ L)

omit [DialectCall d] in
/-- Hooks that do the default in the traced layer satisfy what the traced
refinement theorems ask of them. -/
theorem TraceHooksLaws.of_default [TraceHooksDefault d] : TraceHooksLaws d :=
  ⟨TraceHooksSilent.of_default, TraceHooksFinite.of_default, TraceHooksMonotone.of_default,
    TraceHooksLeaveExit.of_default⟩

omit [DecidableEq d.Ty] [DialectCall d] [TyRefinement d.Ty] in
/-- The default hooks in the traced layer, or no black box: as the traced
layer of marked traces needs it where a tail call reaches a black box
(#293). -/
theorem TraceHooksDefault.or_stepAt {M M' : Module d} {N : Type} [DecidableEq N]
    (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems)
    (h : TraceHooksDefault d ∨ ∀ x, M.func? x = M'.func? x) :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    HooksDefault d (TraceM (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay))) ∨
      ∀ x, M.func? x = M'.func? x :=
  letI := DialectTrace.stepAt (d := d) lay ρ L
  h.imp (fun h => TraceHooksDefault.stepAt (h := h) lay ρ L) id

end Koan
