import Koan.Execution.TraceHooksDialect
import Koan.Execution.TraceFiniteRuns
import Koan.Execution.TraceExitAllowed

/-!
# What the traced refinement theorems ask of a dialect's hooks

The traced theorems that follow a target's run with a source's, through
calls, divergence included, ask three things of what a call does at the
places of a signature (#53), in the dialect's traced layer, wherever a run
names its memories (`TraceHooksLaws`):

* it shows nothing (`TraceHooksSilent`), so a call's entry and exit take no
  step of their own and show no act;
* it has finitely many outcomes (`TraceHooksFinite`), so a diverging
  target's run goes on through one of finitely many entries;
* it is monotone (`TraceHooksMonotone`), so the source's entry allows the
  target's, and what it gives as a call's results is monotone once the
  callee's frame is left, from traced states that refine others or, at
  places that do the default, as a black box compares them
  (`HooksTraceMonotone.leaveExit`).

A dialect whose hooks do the default satisfies all three
(`TraceHooksLaws.of_default`). Where a tail call reaches a black box, the
theorems keep the default hooks at the places of the function that runs
and of both modules' functions (`TraceHooksDefaultOn`) as an alternative hypothesis to there being no
black box, until a black box can speak of tail calls (#293).
-/

namespace Koan

open Memory

variable (d : Dialect) [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectTrace d] [TyRefinement d.Ty]

/-- What the traced refinement theorems ask of a dialect's hooks: they show
nothing, have finitely many outcomes and are monotone. -/
structure TraceHooksLaws : Prop where
  silent : TraceHooksSilent d
  finite : TraceHooksFinite d
  monotone : TraceHooksMonotone d

variable {d}

omit [DecidableEq d.Ty] [DialectCall d] in
/-- Hooks that do the default in the traced layer satisfy what the traced
refinement theorems ask of them. -/
theorem TraceHooksLaws.of_default [TraceHooksDefault d] : TraceHooksLaws d :=
  ⟨TraceHooksSilent.of_default, TraceHooksFinite.of_default, TraceHooksMonotone.of_default⟩

omit [DialectCall d] [TyRefinement d.Ty] in
/-- The default hooks in the traced layer at the places of the function that
runs and of both modules' functions, or no black box: as the traced layer
of marked traces needs it where a tail call reaches a black box (#293). -/
theorem TraceHooksDefaultOn.or_stepAt {f : Func d} {M M' : Module d} {N : Type} [DecidableEq N]
    (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems)
    (h : TraceHooksDefaultOn (f :: M.funcs ++ M'.funcs) ∨ ∀ x, M.func? x = M'.func? x) :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    (M.HooksDefaultOn₂ (TraceM (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay))) M' ∧
      f.HooksDefaultAt (TraceM (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay)))) ∨
      ∀ x, M.func? x = M'.func? x :=
  h.imp (fun h =>
    have h := h.stepAt lay ρ L
    ⟨⟨fun g hg => h g (by simp [hg]), fun g hg => h g (by simp [hg])⟩, h f (by simp)⟩) id

end Koan
