import Koan.Execution.TraceDialect
import Koan.Execution.MemoryTotal

/-!
# The default hooks in the traced layer

A dialect whose calls do the default at each place of a signature, wherever
a run names its memories (`TraceHooksDefault`), does the default in the
traced layer of marked traces too. The theorems that compare two traced runs
call by call ask this: they pair a callee's ops in the two runs from its
entry, so a hook that ran before them, or between two returns, would have
to be paired as well (#53). A dialect whose ops show no event inherits it
from its semantics with memory.
-/

namespace Koan

open Memory

variable (d : Dialect) [TyDenote d.Ty] [DialectSignature d] [DialectEffects d] [DialectTrace d]

/-- What a call does at the places of a signature is the default in the
traced layer, wherever a run names the dialect's memories: no slot, and each
argument and result as it is. -/
class TraceHooksDefault : Prop where
  traceAt : ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
      (L : RunItems),
    letI := DialectTrace.traceAt (d := d) lay ρ L
    HooksDefault d (TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay)))

variable {d}

/-- The hooks that do the default in the traced layer do it in the layer of
marked traces, where they show no step. -/
instance TraceHooksDefault.stepAt [h : TraceHooksDefault d] {N : Type} [DecidableEq N]
    (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems) :
    @HooksDefault d _ _ (TraceM (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay))) _
      (DialectTrace.stepAt (d := d) lay ρ L).toDialectDenote :=
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have hd : HooksDefault d (TraceM (DialectTrace.Acts d) (TraceState N (unitsOf lay))) :=
    h.traceAt lay ρ L
  letI := DialectTrace.stepAt (d := d) lay ρ L
  { resultSlot := fun as t =>
      (congrArg (TraceM.mapActs fun a => [Step.act a]) (hd.resultSlot as t)).trans
        (TraceM.mapActs_pure _ _)
    enterArg := fun as t x =>
      (congrArg (TraceM.mapActs fun a => [Step.act a]) (hd.enterArg as t x)).trans
        (TraceM.mapActs_pure _ _)
    leaveResult := fun as t s x =>
      (congrArg (TraceM.mapActs fun a => [Step.act a]) (hd.leaveResult as t s x)).trans
        (TraceM.mapActs_pure _ _) }

/-- A dialect whose ops show no event does the default in the traced layer
when it does with memory. -/
theorem TraceHooksDefault.of_liftsMem [DecidableEq d.Ty] [DialectCall d] [DialectMemDenote d]
    [LiftsMem d] (hd : MemHooksDefault d) : TraceHooksDefault d where
  traceAt lay ρ L := by
    letI := DialectMemDenote.denoteAt (d := d) lay ρ L
    letI := DialectTrace.traceAt (d := d) lay ρ L
    have hl := LiftsMem.lifts (d := d) lay ρ L
    have h := hd lay ρ L
    exact ⟨fun as t => by rw [← hl.resultSlot, h.resultSlot]; exact MonadMorphism.map_pure _ _,
      fun as t x => by rw [← hl.enterArg, h.enterArg]; exact MonadMorphism.map_pure _ _,
      fun as t s x => by rw [← hl.leaveResult, h.leaveResult]; exact MonadMorphism.map_pure _ _⟩

end Koan
