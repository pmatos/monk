import Koan.Core.CallCopyLaws
import Koan.Core.Trace
import Koan.Execution.MemoryLoadLaws
import Koan.Execution.MemoryStoreLaws
import Koan.Execution.TraceEntersOnce

/-!
# The copies of a call's aggregates have one outcome

The copies that give the core's markers `byval(@L)` and `sret(@L)` their
meaning (#53, stage 4) allocate on the stack and copy units, as the
memories say: from given memories each has one outcome
(`Core.memHooksDeterminate`). So two entries of a core call on the same
arguments, from the same state, give the callee the same environment and
end in the same state (`Core.entersOnce`), as the theorems about a call's
guard ask.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)

local notation "SM" => StateT (Memories N (unitsOf lay)) SetM

/-- A copy of units has one outcome from given memories: the load's
fault, or the store's outcome on the units the load gives. -/
theorem copyUnits_determinate (x : N) (dst src : Pointer) (n al al' : Nat) :
    SetM.Determinate (copyUnits (m := SM) x dst src n al al') := fun S e e' h h' => by
  rcases (copyUnits_load x dst src n al al' S e).1 h with ⟨us, hl, hs⟩ | ⟨f, hl, rfl⟩ <;>
    rcases (copyUnits_load x dst src n al al' S e').1 h' with ⟨us', hl', hs'⟩ | ⟨f', hl', rfl⟩ <;>
    rw [hl] at hl' <;> cases hl'
  · rcases (store_apply x dst us al' S e).1 hs with ⟨_, hs₁, rfl⟩ | ⟨_, hs₁, rfl⟩ <;>
      rcases (store_apply x dst us al' S e').1 hs' with ⟨_, hs₁', rfl⟩ | ⟨_, hs₁', rfl⟩ <;>
      rw [hs₁] at hs₁' <;> cases hs₁' <;> rfl
  · rfl

/-- A copy or a move of a defined length has one outcome from given
memories. -/
theorem copyLenRule_determinate (k : CopyKind) (n len : Nat) (d s : PoisonOr Pointer) :
    SetM.Determinate (copyLenRule (m := SM) lay ρ k n len d s) :=
  copyLenRule_cases k n lay ρ (P := SetM.Determinate)
    (by rw [← SetM.statePure_lift]; exact SetM.Determinate.pure _)
    (fun r => by rw [← SetM.stateUB_lift]; exact SetM.Determinate.ub r)
    (fun d s len => (copyUnits_determinate lay _ d s len 1 1).map _) len d s

/-- A fresh stack allocation of a layout's shape has one outcome from
given memories. -/
theorem copyAlloc_determinate (l : Name) (n : Nat) :
    SetM.Determinate (copyAlloc (m := SM) lay ρ L l n) := by
  unfold copyAlloc
  split
  · exact SetM.Determinate.map _ (SetM.Determinate.of_fun _)
  · exact SetM.Determinate.ub _

variable (as : List Attr)

/-- A result's slot has one outcome from given memories. -/
theorem slotRule_determinate (t : Ty) : SetM.Determinate (slotRule (m := SM) lay ρ L as t) := by
  cases t <;> try exact SetM.Determinate.pure _
  unfold slotRule
  split
  · exact (copyAlloc_determinate lay ρ L _ _).map _
  · exact SetM.Determinate.pure _

/-- The argument a callee receives has one outcome from given memories. -/
theorem byvalRule_determinate (t : Ty) (x : ⟦t⟧) :
    SetM.Determinate (byvalRule (m := SM) lay ρ L as t x) := by
  cases t <;> try exact SetM.Determinate.pure _
  unfold byvalRule
  split
  · exact (copyAlloc_determinate lay ρ L _ _).bind fun _ =>
      (copyLenRule_determinate lay ρ .copy _ _ _ _).map _
  · exact SetM.Determinate.pure _

/-- The result a call gives has one outcome from given memories. -/
theorem sretRule_determinate (t : Ty) (slot : Option ⟦t⟧) (x : ⟦t⟧) :
    SetM.Determinate (sretRule (m := SM) lay ρ L as t slot x) := by
  cases t <;> try exact SetM.Determinate.pure _
  cases slot
  · exact SetM.Determinate.pure _
  unfold sretRule
  split
  · exact (copyLenRule_determinate lay ρ .copy _ _ _ _).map _
  · exact SetM.Determinate.ub _
  · exact SetM.Determinate.pure _

end Koan.Core

namespace Koan

open Core Memory

/-- What a call of the core does at the places of a signature, its copies
of `byval` arguments and `sret` results (#53), has one outcome from given
memories, wherever a run names the core's memories. -/
theorem Core.memHooksDeterminate : MemHooksDeterminate CoreDialect := fun lay ρ L => by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  exact ⟨fun as t => slotRule_determinate lay ρ L as t,
    fun as t x => byvalRule_determinate lay ρ L as t x,
    fun as t s x => sretRule_determinate lay ρ L as t s x⟩

/-- The same holds where a run's assembly has no computation, the memory
rules of the core's restriction to ordinary instructions. -/
theorem Core.ordinary_memHooksDeterminate :
    letI := Core.ordinaryMemory
    MemHooksDeterminate CoreDialect := fun lay ρ L => by
  letI := DialectMemDenote.denoteAt (self := Core.ordinaryMemory) lay ρ L
  exact ⟨fun as t => slotRule_determinate lay ρ L as t,
    fun as t x => byvalRule_determinate lay ρ L as t x,
    fun as t s x => sretRule_determinate lay ρ L as t s x⟩

/-- Two entries of a core call on the same arguments, from the same state,
give the callee the same environment and end in the same state, in the
layer of marked traces, wherever a run names the core's memories. -/
theorem Core.entersOnce {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : DialectEffects.Mem CoreDialect → N) (L : RunItems) :
    letI := Core.ordinaryMemory
    letI := DialectTrace.stepAt (d := CoreDialect) lay ρ L
    EntersOnce (Step (DialectTrace.Acts CoreDialect)) N (unitsOf lay) CoreDialect :=
  letI := Core.ordinaryMemory
  EntersOnce.ofLift Core.traceHooksLift Core.ordinary_memHooksDeterminate lay ρ L

end Koan
