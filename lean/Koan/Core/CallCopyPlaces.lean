import Koan.Core.CallCopyLaws
import Koan.Execution.PlaceEffects
import Koan.Execution.PlaceCalls

/-!
# The declared effects of the copies of a call's aggregates

A marked place of the core declares that its copies (#53, stage 4) may
read, write and allocate in the memory of its pointer and may end in UB
(`Core.placeEffects`). The declarations are sound: a place that declares
no memory, or no UB, holds no marker of a copy, so what a call does there
is the default, which ignores the memories and is never UB; and no place
gives poison, since a slot, a copied argument and a copied result are
pointers to fresh or given memory, never poison, and an unmarked place
gives its argument or result as it is.
-/

namespace Koan.Core

open Memory

/-- A place that declares that it touches no memory holds no marker of a
copy. -/
theorem unmarked_of_touchesNoMemory {as : List Attr} {t : Ty}
    (h : (placeEffects as t).TouchesNoMemory) : ∀ n, t = .ptr n → copyMarked as = false := by
  rintro n rfl
  cases hm : copyMarked as
  · rfl
  · exact absurd (List.mem_singleton_self n) (by simpa [placeEffects, hm, MemSet.Has] using (h n).1)

/-- A place that declares that it is never UB holds no marker of a copy. -/
theorem unmarked_of_noUB {as : List Attr} {t : Ty} (h : (placeEffects as t).mayUB = false) :
    ∀ n, t = .ptr n → copyMarked as = false := by
  rintro n rfl
  cases hm : copyMarked as
  · rfl
  · simp [placeEffects, hm] at h

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)

local notation "SM" => StateT (Memories N (unitsOf lay)) SetM

omit [DecidableEq N] in
/-- An outcome of a computation that returns at once is its value, with
the memories it started from. -/
theorem pure_ok {α : Type} {a b : α} {S S' : Memories N (unitsOf lay)}
    (h : (pure a : SM α) S (.ok (b, S'))) : b = a ∧ S' = S := by
  cases h
  exact ⟨rfl, rfl⟩

/-- A result's slot holds no poison. -/
theorem slotRule_clean (as : List Attr) (t : Ty) (S : Memories N (unitsOf lay))
    (o : Option ⟦t⟧) (S' : Memories N (unitsOf lay))
    (h : slotRule (m := SM) lay ρ L as t S (.ok (o, S'))) :
    ∀ v, o = some v → ¬ Ty.IsPoison v := by
  cases t with
  | int _ | float _ _ => rintro v rfl; exact nomatch (pure_ok lay h).1
  | ptr n =>
    revert h
    unfold slotRule
    split <;> intro h
    · rcases (SetM.stateMap_apply _ _ S _).1 h with ⟨r, S₁, -, he⟩ | ⟨_, _, he⟩ <;> cases he
      rintro v ⟨⟩ hv
      exact nomatch hv
    · rintro v rfl; exact nomatch (pure_ok lay h).1

/-- The argument a callee receives is a pointer to a fresh copy, or the
argument as it is, so it holds no poison when the argument holds none. -/
theorem byvalRule_clean (as : List Attr) (t : Ty) (x : ⟦t⟧) (S : Memories N (unitsOf lay))
    (y : ⟦t⟧) (S' : Memories N (unitsOf lay))
    (h : byvalRule (m := SM) lay ρ L as t x S (.ok (y, S'))) (hx : ¬ Ty.IsPoison x) :
    ¬ Ty.IsPoison y := by
  cases t with
  | int _ | float _ _ => rw [(pure_ok lay h).1]; exact hx
  | ptr n =>
    revert h
    unfold byvalRule
    split <;> intro h
    · rcases (SetM.stateBind_apply _ _ S _).1 h with ⟨r, S₁, -, h₂⟩ | ⟨_, _, he⟩
      · rcases (SetM.stateMap_apply _ _ S₁ _).1 h₂ with ⟨_, _, -, he⟩ | ⟨_, _, he⟩ <;> cases he
        exact fun hv => nomatch hv
      · cases he
    · rw [(pure_ok lay h).1]; exact hx

/-- The result a call gives is its slot, or the result as it is, so it holds
no poison when the slot and the result hold none. -/
theorem sretRule_clean (as : List Attr) (t : Ty) (slot : Option ⟦t⟧) (x : ⟦t⟧)
    (S : Memories N (unitsOf lay)) (y : ⟦t⟧) (S' : Memories N (unitsOf lay))
    (h : sretRule (m := SM) lay ρ L as t slot x S (.ok (y, S')))
    (hs : ∀ v, slot = some v → ¬ Ty.IsPoison v) (hx : ¬ Ty.IsPoison x) : ¬ Ty.IsPoison y := by
  cases t with
  | int _ | float _ _ => rw [(pure_ok lay h).1]; exact hx
  | ptr n =>
    cases slot with
    | none => rw [(pure_ok lay h).1]; exact hx
    | some v =>
      revert h
      unfold sretRule
      split <;> intro h
      · rcases (SetM.stateMap_apply _ _ S _).1 h with ⟨_, _, -, he⟩ | ⟨_, _, he⟩ <;> cases he
        exact hs _ rfl
      · exact nomatch h
      · rw [(pure_ok lay h).1]; exact hx

end Koan.Core

namespace Koan

open Core Memory

variable {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem CoreDialect → N) (L : RunItems)

/-- What a call of the core does at a place that declares no memory ignores
the memories: the place holds no marker of a copy, so the call does the
default there. -/
theorem Core.placesIgnoreMemory :
    letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
    PlacesIgnoreMemory CoreDialect N (unitsOf lay) := by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  intro as t ht
  obtain ⟨h₁, h₂, h₃⟩ := copyRules_unmarked (m := StateT (Memories N (unitsOf lay)) SetM)
    lay ρ L (unmarked_of_touchesNoMemory ht)
  refine ⟨?_, fun x => ?_, fun slot x => ?_⟩
  · show IgnoresMemory (slotRule lay ρ L as t)
    rw [h₁]; exact IgnoresMemory.of_pure _
  · show IgnoresMemory (byvalRule lay ρ L as t x)
    rw [h₂]; exact IgnoresMemory.of_pure _
  · show IgnoresMemory (sretRule lay ρ L as t slot x)
    rw [h₃]; exact IgnoresMemory.of_pure _

/-- The core's places are sound in their effects, wherever a run names its
memories: a place that declares no UB holds no marker of a copy, so the
call does the default there, and no place gives poison on operands with
none. -/
theorem Core.lawfulPlaces :
    letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
    LawfulDialectPlaces CoreDialect N (unitsOf lay) := by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  refine ⟨fun as t ht => ?_, fun as t _ => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := copyRules_unmarked (m := StateT (Memories N (unitsOf lay)) SetM)
      lay ρ L (unmarked_of_noUB ht)
    refine ⟨?_, fun x => ?_, fun slot x => ?_⟩
    · show NoUB (slotRule lay ρ L as t)
      rw [h₁]; exact fun _ _ h => nomatch h
    · show NoUB (byvalRule lay ρ L as t x)
      rw [h₂]; exact fun _ _ h => nomatch h
    · show NoUB (sretRule lay ρ L as t slot x)
      rw [h₃]; exact fun _ _ h => nomatch h
  · exact ⟨fun S o S' h => slotRule_clean lay ρ L as t S o S' h,
      fun x S y S' h hx => byvalRule_clean lay ρ L as t x S y S' h hx,
      fun slot x S y S' h hs hx => sretRule_clean lay ρ L as t slot x S y S' h hs hx⟩

end Koan
