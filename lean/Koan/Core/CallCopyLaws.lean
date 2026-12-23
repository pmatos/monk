import Koan.Core.CallCopies
import Koan.Core.MemCopyLaws
import Koan.Core.PtrIntLaws
import Koan.Execution.MemoryAllocLaws
import Koan.Execution.MemoryBindLaws
import Koan.Execution.MemoryFinite

/-!
# The laws of the copies of a call's aggregates

The copies that give the core's markers `byval(@L)` and `sret(@L)` their
meaning (#53, stage 4) obey, in the state layer over the set monad, the
laws that the theorems about calls ask of what a call does at the places
of a signature: each has an outcome from any memories, has finitely many
outcomes, and is monotone. A result's slot is a fresh allocation, the same
from memories that refine others, since memories that refine others have
the same allocations; a copy on a pointer that refines another refines the
other's copy.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)

local notation "SM" => StateT (Memories N (unitsOf lay)) SetM

section

variable (k : CopyKind) (n : Nat)

/-- A copy or a move of a defined length has an outcome from any
memories. -/
theorem copyLenRule_hasOutcome (len : Nat) (d s : PoisonOr Pointer) :
    HasOutcome (copyLenRule (m := SM) lay ρ k n len d s) :=
  copyLenRule_cases k n lay ρ (hasOutcome_lift ⟨_, rfl⟩) (fun _ => hasOutcome_lift ⟨_, rfl⟩)
    (fun d s len => (copyUnits_hasOutcome (unit := unitsOf lay) _ d s len 1 1).map _) len d s

/-- A copy or a move of a defined length has finitely many outcomes that
end, from any memories. -/
theorem copyLenRule_finitelyMany (len : Nat) (d s : PoisonOr Pointer) :
    FinitelyMany (copyLenRule (m := SM) lay ρ k n len d s) := by
  refine copyLenRule_cases k n lay ρ (P := FinitelyMany)
    (FinitelyMany.lift ⟨[HVector.nil], fun _ h => by cases h; exact List.mem_singleton_self _⟩)
    (fun _ => FinitelyMany.lift ⟨[], fun _ h => nomatch h⟩) (fun d s len => ?_) len d s
  intro S
  obtain ⟨C, hC⟩ := copyUnits_finitelyMany (unit := unitsOf lay) (ρ n) d s len 1 1 S
  refine ⟨C.map fun r => (HVector.nil, r.2), fun x hx => ?_⟩
  rcases (SetM.stateMap_apply _ _ S _).1 hx with ⟨u, S', hp, he⟩ | ⟨_, _, he⟩ <;> cases he
  exact List.mem_map.2 ⟨(u, S'), hC _ hp, rfl⟩

end

/-- UB refines itself. -/
theorem stateRefinedBy_ub {α : Type} (r : α → α → Prop) (why : String) :
    StateRefinedBy r (MonadUB.ub why : SM α) (MonadUB.ub why) :=
  fun _ _ _ e he => by cases he; exact ⟨_, rfl, trivial⟩

variable (l : Name) (n : Nat)

/-- The allocation of a copy has an outcome from any memories. -/
theorem copyAlloc_hasOutcome : HasOutcome (copyAlloc (m := SM) lay ρ L l n) := by
  unfold copyAlloc
  split
  · exact (alloc_hasOutcome _ _ _ _).map _
  · exact fun _ => ⟨_, rfl⟩

/-- The allocation of a copy has at most one outcome that ends. -/
theorem copyAlloc_finitelyMany : FinitelyMany (copyAlloc (m := SM) lay ρ L l n) := by
  unfold copyAlloc
  split
  · next p _ =>
    intro S
    refine ⟨[(((S.alloc (ρ n) .stack p.size p.align).1, p.size),
      (S.alloc (ρ n) .stack p.size p.align).2)], fun x hx => ?_⟩
    rcases (SetM.stateMap_apply _ _ S _).1 hx with ⟨u, S', hp, he⟩ | ⟨_, _, he⟩ <;> cases he
    cases hp
    exact List.mem_singleton_self _
  · exact fun _ => ⟨[], fun _ h => nomatch h⟩

/-- From memories that refine others, the allocation of a copy gives the
same pointer and memories that refine the others'. -/
theorem copyAlloc_refines :
    StateRefinedBy Eq (copyAlloc (m := SM) lay ρ L l n) (copyAlloc lay ρ L l n) := by
  unfold copyAlloc
  split
  · exact StateRefinedBy.map _ (fun h => by rw [h]) (alloc_refines _ _ _ _)
  · exact stateRefinedBy_ub lay Eq _

variable (as : List Attr)

/-- A result's slot has an outcome from any memories. -/
theorem slotRule_hasOutcome (t : Ty) : HasOutcome (slotRule (m := SM) lay ρ L as t) := by
  cases t <;> try exact HasOutcome.pure _
  unfold slotRule
  split
  · exact (copyAlloc_hasOutcome lay ρ L _ _).map _
  · exact HasOutcome.pure _

/-- A result's slot has at most one outcome that ends. -/
theorem slotRule_finitelyMany (t : Ty) : FinitelyMany (slotRule (m := SM) lay ρ L as t) := by
  cases t <;> try exact FinitelyMany.pure _
  unfold slotRule
  split
  · exact finitelyMany_map _ (copyAlloc_finitelyMany lay ρ L _ _)
  · exact FinitelyMany.pure _

/-- From memories that refine others, a result's slot is the same slot,
with memories that refine the others'. -/
theorem slotRule_refines (t : Ty) :
    StateRefinedBy Eq (slotRule (m := SM) lay ρ L as t) (slotRule lay ρ L as t) := by
  cases t <;> try exact StateRefinedBy.pure rfl
  unfold slotRule
  split
  · exact StateRefinedBy.map _ (fun h => by rw [h]) (copyAlloc_refines lay ρ L _ _)
  · exact StateRefinedBy.pure rfl

/-- The argument a callee receives has an outcome from any memories. -/
theorem byvalRule_hasOutcome (t : Ty) (x : ⟦t⟧) :
    HasOutcome (byvalRule (m := SM) lay ρ L as t x) := by
  cases t <;> try exact HasOutcome.pure _
  unfold byvalRule
  split
  · exact (copyAlloc_hasOutcome lay ρ L _ _).bind fun _ =>
      (copyLenRule_hasOutcome lay ρ .copy _ _ _ _).map _
  · exact HasOutcome.pure _

/-- The argument a callee receives has finitely many outcomes that end. -/
theorem byvalRule_finitelyMany (t : Ty) (x : ⟦t⟧) :
    FinitelyMany (byvalRule (m := SM) lay ρ L as t x) := by
  cases t <;> try exact FinitelyMany.pure _
  unfold byvalRule
  split
  · exact (copyAlloc_finitelyMany lay ρ L _ _).bind fun _ =>
      finitelyMany_map _ (copyLenRule_finitelyMany lay ρ .copy _ _ _ _)
  · exact FinitelyMany.pure _

/-- On an argument that refines another, the argument a callee receives
refines the one it receives on the other, from memories that refine the
other's: the same fresh copy, of units that refine the other's. -/
theorem byvalRule_refines (t : Ty) (x x' : ⟦t⟧) (hx : TyRefinement.IsRefinedBy x x') :
    StateRefinedBy TyRefinement.IsRefinedBy (byvalRule (m := SM) lay ρ L as t x)
      (byvalRule lay ρ L as t x') := by
  cases t <;> try exact StateRefinedBy.pure hx
  unfold byvalRule
  split
  · refine StateRefinedBy.bind (copyAlloc_refines lay ρ L _ _) fun r r' hr => ?_
    cases hr
    exact StateRefinedBy.map _ (fun _ => Ty.isRefinedBy_refl _)
      (copyLenRule_refines .copy _ lay ρ _ (PoisonOr.isRefinedBy_refl _) hx)
  · exact StateRefinedBy.pure hx

/-- The result a call gives has an outcome from any memories. -/
theorem sretRule_hasOutcome (t : Ty) (slot : Option ⟦t⟧) (x : ⟦t⟧) :
    HasOutcome (sretRule (m := SM) lay ρ L as t slot x) := by
  unfold sretRule
  split
  · split
    · exact (copyLenRule_hasOutcome lay ρ .copy _ _ _ _).map _
    · exact fun _ => ⟨_, rfl⟩
    · exact HasOutcome.pure _
  · exact HasOutcome.pure _

/-- The result a call gives has finitely many outcomes that end. -/
theorem sretRule_finitelyMany (t : Ty) (slot : Option ⟦t⟧) (x : ⟦t⟧) :
    FinitelyMany (sretRule (m := SM) lay ρ L as t slot x) := by
  unfold sretRule
  split
  · split
    · exact finitelyMany_map _ (copyLenRule_finitelyMany lay ρ .copy _ _ _ _)
    · exact fun _ => ⟨[], fun _ h => nomatch h⟩
    · exact FinitelyMany.pure _
  · exact FinitelyMany.pure _

/-- On a result that refines another, with the same slot, the result a
call gives refines the one it gives on the other, from memories that refine
the other's: the slot, holding units that refine the other's. -/
theorem sretRule_refines (t : Ty) (slot : Option ⟦t⟧) (x x' : ⟦t⟧)
    (hx : TyRefinement.IsRefinedBy x x') :
    StateRefinedBy TyRefinement.IsRefinedBy (sretRule (m := SM) lay ρ L as t slot x)
      (sretRule lay ρ L as t slot x') := by
  cases t <;> try exact StateRefinedBy.pure hx
  cases slot with
  | none => exact StateRefinedBy.pure hx
  | some slot =>
    unfold sretRule
    split
    · exact StateRefinedBy.map _ (fun _ => Ty.isRefinedBy_refl _)
        (copyLenRule_refines .copy _ lay ρ _ (PoisonOr.isRefinedBy_refl (_ : PoisonOr Pointer)) hx)
    · exact stateRefinedBy_ub lay _ _
    · exact StateRefinedBy.pure hx

end Koan.Core

namespace Koan

open Core Memory

/-- What a call of the core does at the places of a signature, its copies
of `byval` arguments and `sret` results (#53), has an outcome from any
memories, wherever a run names the core's memories. -/
theorem Core.memHooksTotal : MemHooksTotal CoreDialect := fun lay ρ L => by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  exact ⟨fun as t => slotRule_hasOutcome lay ρ L as t,
    fun as t x => byvalRule_hasOutcome lay ρ L as t x,
    fun as t s x => sretRule_hasOutcome lay ρ L as t s x⟩

/-- What a call of the core does at the places of a signature is monotone
with memory, wherever a run names the core's memories. -/
theorem Core.memHooksMonotone : MemHooksMonotone CoreDialect := fun lay ρ L => by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  exact ⟨fun as t => slotRule_refines lay ρ L as t,
    fun as t x x' hx => byvalRule_refines lay ρ L as t x x' hx,
    fun as t s x x' hx => sretRule_refines lay ρ L as t s x x' hx⟩

/-- What a call of the core does at the places of a signature has finitely
many outcomes with memory, wherever a run names the core's memories. -/
theorem Core.memHooksFinite {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : DialectEffects.Mem CoreDialect → N) (L : RunItems) :
    letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
    HooksFinite (Memories N (unitsOf lay)) CoreDialect := by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  exact ⟨fun as t => slotRule_finitelyMany lay ρ L as t,
    fun as t x => byvalRule_finitelyMany lay ρ L as t x,
    fun as t s x => sretRule_finitelyMany lay ρ L as t s x⟩

end Koan
