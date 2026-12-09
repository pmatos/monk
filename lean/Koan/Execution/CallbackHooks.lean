import Koan.Execution.CallbackRuns
import Koan.Execution.TraceHooks

/-!
# The default hooks in a run with callbacks

A run with callbacks lifts a dialect's hooks from its traced layer, so the
hooks are the defaults here when they are there. The marked run shows no step
for them.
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

end Koan.CallbackWorld
