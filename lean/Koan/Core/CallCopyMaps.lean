import Koan.Core.CallCopies
import Koan.Core.RuleMaps

/-!
# The copies of a call's aggregates under a morphism

A morphism between two monads with memory that keeps choice, UB,
allocation, loads and stores maps the copies of a call's aggregates in the
one to the same copies in the other (#53, stage 4): the slot of an `sret`
result, the copy of a `byval` argument and the copy of an `sret` result
into its slot. The core's semantics with memory maps through the state
layer over the tree of choices and the set monad by them
(`memDenoteIn_mapsDenote`).
-/

namespace Koan.Core

open Memory

variable {N : Type} {μ ν : Type → Type} [Monad μ] [Monad ν] [MonadChoice μ] [MonadChoice ν]
  [MonadUB μ] [MonadUB ν] (lay : N → MemLayout) (ρ : Mem → N)
  [MonadMemory N (unitsOf lay) μ] [MonadMemory N (unitsOf lay) ν] (φ : MonadMorphism μ ν)
  (hk : φ.KeepsChoiceUB)

include hk in
/-- A morphism that keeps UB, loads and stores maps a copy or a move of a
defined length in the one monad to the same copy in the other. -/
theorem copyLenRule_map
    (hl : ∀ x p k al, φ.map (MonadMemory.load (m := μ) x p k al) = MonadMemory.load x p k al)
    (hs : ∀ x p us al, φ.map (MonadMemory.store (m := μ) x p us al) = MonadMemory.store x p us al)
    (k : CopyKind) (n len : Nat) (d s : PoisonOr Pointer) :
    φ.map (copyLenRule (m := μ) lay ρ k n len d s) = copyLenRule lay ρ k n len d s := by
  unfold copyLenRule
  split
  · exact φ.map_pure _
  · match d, s with
    | .value d, .value s =>
      dsimp only
      split
      · exact hk.ub _
      · refine (φ.map_map _ _).trans (congrArg _ ?_)
        unfold copyUnits
        rw [φ.map_bind, hl]
        exact congrArg _ (funext fun _ => hs _ _ _ _)
    | .poison, _ | .value _, .poison => exact hk.ub _

variable (L : RunItems)
  (ha : ∀ x k size al, φ.map (MonadMemory.alloc (m := μ) x k size al) = MonadMemory.alloc x k size al)

include hk ha in
/-- A morphism that keeps UB and allocation maps the allocation of a copy
in the one monad to the same allocation in the other. -/
theorem copyAlloc_map (l : Name) (n : Nat) :
    φ.map (copyAlloc (m := μ) lay ρ L l n) = copyAlloc lay ρ L l n := by
  unfold copyAlloc
  split
  · exact (φ.map_map _ _).trans (congrArg _ (ha _ _ _ _))
  · exact hk.ub _

include hk ha in
/-- A morphism that keeps UB and allocation maps the making of a result's
slot in the one monad to the same in the other. -/
theorem slotRule_map (as : List Attr) (t : Ty) :
    φ.map (slotRule (m := μ) lay ρ L as t) = slotRule lay ρ L as t := by
  cases t with
  | ptr n =>
    simp only [slotRule]
    split
    · exact (φ.map_map _ _).trans (congrArg _ (copyAlloc_map lay ρ φ hk L ha _ _))
    · exact φ.map_pure _
  | int _ | float _ _ => exact φ.map_pure _

variable (hl : ∀ x p k al, φ.map (MonadMemory.load (m := μ) x p k al) = MonadMemory.load x p k al)
  (hs : ∀ x p us al, φ.map (MonadMemory.store (m := μ) x p us al) = MonadMemory.store x p us al)

include hk ha hl hs in
/-- A morphism that keeps UB, allocation, loads and stores maps the copy of
a `byval` argument in the one monad to the same copy in the other. -/
theorem byvalRule_map (as : List Attr) (t : Ty) (x : ⟦t⟧) :
    φ.map (byvalRule (m := μ) lay ρ L as t x) = byvalRule lay ρ L as t x := by
  cases t with
  | ptr n =>
    simp only [byvalRule]
    split
    · rw [φ.map_bind, copyAlloc_map lay ρ φ hk L ha]
      exact congrArg _ (funext fun _ =>
        (φ.map_map _ _).trans (congrArg _ (copyLenRule_map lay ρ φ hk hl hs _ _ _ _ _)))
    · exact φ.map_pure _
  | int _ | float _ _ => exact φ.map_pure _

include hk hl hs in
/-- A morphism that keeps UB, loads and stores maps the copy of an `sret`
result into its slot in the one monad to the same copy in the other. -/
theorem sretRule_map (as : List Attr) (t : Ty) (slot : Option ⟦t⟧) (x : ⟦t⟧) :
    φ.map (sretRule (m := μ) lay ρ L as t slot x) = sretRule lay ρ L as t slot x := by
  cases t with
  | ptr n =>
    cases slot with
    | some slot =>
      simp only [sretRule]
      split
      · exact (φ.map_map _ _).trans (congrArg _ (copyLenRule_map lay ρ φ hk hl hs _ _ _ _ _))
      · exact hk.ub _
      · exact φ.map_pure _
    | none => exact φ.map_pure _
  | int _ | float _ _ => cases slot <;> exact φ.map_pure _

end Koan.Core
