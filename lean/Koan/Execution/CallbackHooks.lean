import Koan.Execution.CallbackRuns
import Koan.Execution.TraceHooksDialect
import Koan.Execution.CallbackRefine

/-!
# The hooks in a run with callbacks

A run with callbacks lifts a dialect's hooks from its traced layer, so the
hooks are the defaults here when they are there. The marked run shows no step
for them.

The theorems on runs with callbacks ask two things of the hooks of a run
with callbacks, at one naming of its memories (`CallbackHooksLaws`): they
show nothing, and they are monotone, which makes what they give as a call's
results monotone once the callee's frame is left
(`HooksTraceMonotone.leaveExit`). They ask that the hooks have finitely many
outcomes with the rest of a run's rules (`Finite`). Default hooks satisfy
both (`CallbackHooksLaws.of_default`). Hooks that do the default in the
traced layer at the places of some functions do it there in a run with
callbacks too (`TraceHooksDefaultOn.marked`), as a black box that a tail
call reaches needs (#293).
-/

namespace Koan.CallbackWorld

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DialectEffects d] [DialectTrace d]
  {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (items : RunItems)

/-- A value, its acts mapped and then marked, is the value: it shows nothing
to map or mark. -/
theorem mark_mapActs_pure {A B σ α : Type} (g : A → List B) (a : α) :
    mark false (TraceM.mapActs g (pure a : TraceM A σ α)) = pure a := by
  rw [TraceM.mapActs_pure]
  exact TraceM.mapActs_pure _ _

/-- A dialect whose hooks are the defaults in its traced layer has them as the
defaults in a run with callbacks, at every naming of its memories. -/
instance markedOps_hooksDefault [h : TraceHooksDefault d] :
    @HooksDefault d _ _ (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))) _
      (markedOps (d := d) lay ρ items) :=
  letI := DialectTrace.traceAt (d := d) lay ρ items
  have hd : HooksDefault d (TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay))) :=
    h.traceAt lay ρ items
  letI := markedOps (d := d) lay ρ items
  { resultSlot := fun as t =>
      (congrArg (fun x => mark false (TraceM.mapActs inject x)) (hd.resultSlot as t)).trans
        (mark_mapActs_pure _ _)
    enterArg := fun as t x =>
      (congrArg (fun y => mark false (TraceM.mapActs inject y)) (hd.enterArg as t x)).trans
        (mark_mapActs_pure _ _)
    leaveResult := fun as t s x =>
      (congrArg (fun y => mark false (TraceM.mapActs inject y)) (hd.leaveResult as t s x)).trans
        (mark_mapActs_pure _ _) }

/-- A dialect whose hooks do the default in its traced layer at the places of
a function does it there in a run with callbacks. -/
theorem Func.HooksDefaultAt.marked {g : Func d}
    (h : letI := DialectTrace.traceAt (d := d) lay ρ items
      g.HooksDefaultAt (TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay)))) :
    letI := markedOps (d := d) lay ρ items
    g.HooksDefaultAt (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))) :=
  letI := DialectTrace.traceAt (d := d) lay ρ items
  letI := markedOps (d := d) lay ρ items
  { resultSlot := fun as ha t =>
      (congrArg (fun x => mark false (TraceM.mapActs inject x)) (h.resultSlot as ha t)).trans
        (mark_mapActs_pure _ _)
    enterArg := fun as ha t x =>
      (congrArg (fun y => mark false (TraceM.mapActs inject y)) (h.enterArg as ha t x)).trans
        (mark_mapActs_pure _ _)
    leaveResult := fun as ha t s x =>
      (congrArg (fun y => mark false (TraceM.mapActs inject y)) (h.leaveResult as ha t s x)).trans
        (mark_mapActs_pure _ _) }

variable [DecidableEq d.Ty] in
/-- A dialect whose hooks do the default in its traced layer at the places of
the functions of a list does it there in a run with callbacks. -/
theorem TraceHooksDefaultOn.marked {fs : List (Func d)} (h : TraceHooksDefaultOn fs) :
    letI := markedOps (d := d) lay ρ items
    ∀ g ∈ fs, g.HooksDefaultAt (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))) :=
  fun g hg => Func.HooksDefaultAt.marked lay ρ items (h lay ρ items g hg)

variable [DecidableEq d.Ty] [DialectCall d] [TyRefinement d.Ty] in
/-- What the theorems on runs with callbacks ask of a dialect's hooks at one
naming of its memories: in a run with callbacks, they show nothing and they
are monotone. -/
structure CallbackHooksLaws : Prop where
  silent : letI := markedOps (d := d) lay ρ items
    HooksSilent (Step (Acts d)) (TraceState N (unitsOf lay)) d
  monotone : letI := markedOps (d := d) lay ρ items
    HooksTraceMonotone (Step (Acts d)) (TraceState N (unitsOf lay)) d

variable [TyRefinement d.Ty] in
/-- Hooks that do the default in a dialect's traced layer satisfy what the
theorems on runs with callbacks ask of them. -/
theorem CallbackHooksLaws.of_default [TraceHooksDefault d] : CallbackHooksLaws lay ρ items :=
  letI := markedOps (d := d) lay ρ items
  ⟨HooksSilent.of_default (markedOps_hooksDefault lay ρ items),
    HooksTraceMonotone.of_default (markedOps_hooksDefault lay ρ items)⟩

end Koan.CallbackWorld
