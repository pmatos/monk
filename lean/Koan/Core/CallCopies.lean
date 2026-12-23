import Koan.Core.Alloca
import Koan.Core.CallMarkers
import Koan.Core.MemCopy
import Koan.Execution.RunItems

/-!
# The copies of a call's aggregates

This section gives the core's markers `byval(@L)` and `sret(@L)` their
meaning (#53, stage 4; ADR-2026-11-09-1550), through what a call does at
the places of its callee's signature. Each marker names a layout `@L` of
the module, and belongs to a place of type `ptr<N>`, in the memory of the
layout:

* a parameter marked `byval(@L)` receives a fresh copy of the caller's
  aggregate. On entering the callee's frame, the call allocates the size
  of `@L` on the stack of memory `N`, with its alignment, in the callee's
  frame, copies that many units from the pointer the caller passed, and
  gives the callee the pointer to the copy. Leaving the frame frees the
  copy, as it frees every stack allocation of the frame;
* a result marked `sret(@L)` is written into memory that the caller
  provides, as the human ruled on 2026-12-05 on #53 (Q1 A). Before the
  callee's frame is entered, the call allocates the size of `@L` on the
  stack of memory `N`, with its alignment, in the caller's frame: the
  result's slot. Before the callee's frame is left, it copies that many
  units from the pointer the callee returns into the slot, and the call's
  result is the pointer to the slot. The slot lives until the caller
  returns. An `sret` result is a function's only result (Q3 A).

Each copy is the core's `memcpy` of a defined length (`copyLenRule`): UB
through a poison pointer, and the copy of units, poison ones and pointers
with their provenance included, otherwise. The fresh allocation never
overlaps the units it copies. A layout that the run does not know, which
validation rules out, makes the place UB. A place with no marker, or a
marker on a type other than a pointer, does nothing: no slot, and its
argument and result as they are.
-/

namespace Koan.Core

open Memory

/-- Why a marked place whose layout the run does not know is UB. -/
def unknownCopyLayout : String := "a byval or sret marker names a layout the run does not know"

variable {N : Type} {m : Type → Type} [Monad m] [MonadUB m]

/-- A fresh stack allocation of the shape of the layout `l` in the core's
memory `n`, where the run's layouts are `L`: the pointer to its first
unit, or UB when the run does not know `l`. -/
def copyAlloc (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)
    [MonadMemory N (unitsOf lay) m] (l : Name) (n : Nat) : m (Pointer × Nat) :=
  match L.layout? l with
  | some p => (fun q => (q, p.size)) <$> MonadMemory.alloc (ρ n) .stack p.size p.align
  | none => MonadUB.ub unknownCopyLayout

/-- The rule of making a result's slot: for `sret(@L)` on `ptr<N>`, a fresh
stack allocation of `@L`'s shape in the current frame, the caller's; no
slot otherwise. -/
def slotRule (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)
    [MonadMemory N (unitsOf lay) m] (as : List Attr) : (t : Ty) → m (Option ⟦t⟧)
  | .ptr n => match sretLayout? as with
    | some l => (fun r => some (.value r.1)) <$> copyAlloc lay ρ L l n
    | none => pure none
  | _ => pure none

/-- The rule of giving a callee an argument: for `byval(@L)` on `ptr<N>`,
a fresh stack allocation of `@L`'s shape in the current frame, the
callee's, filled with a copy of the units the argument points to, and the
pointer to the copy; the argument as it is otherwise. -/
def byvalRule (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)
    [MonadMemory N (unitsOf lay) m] (as : List Attr) : (t : Ty) → ⟦t⟧ → m ⟦t⟧
  | .ptr n, x => match byvalLayout? as with
    | some l => copyAlloc lay ρ L l n >>= fun r =>
        (fun _ => (.value r.1 : PoisonOr Pointer)) <$> copyLenRule lay ρ .copy n r.2 (.value r.1) x
    | none => pure x
  | _, x => pure x

/-- The rule of giving a call its result, given its slot: for `sret(@L)`
on `ptr<N>` with a slot, a copy of the units the callee's result points to
into the slot, and the pointer to the slot; the result as it is
otherwise. -/
def sretRule (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)
    [MonadMemory N (unitsOf lay) m] (as : List Attr) : (t : Ty) → Option ⟦t⟧ → ⟦t⟧ → m ⟦t⟧
  | .ptr n, some slot, x => match sretLayout? as, L.layout? <$> sretLayout? as with
    | some _, some (some p) => (fun _ => slot) <$> copyLenRule lay ρ .copy n p.size slot x
    | some _, _ => MonadUB.ub unknownCopyLayout
    | none, _ => pure x
  | _, _, x => pure x

/-- At a place with no marker of a copy, or of a type other than a
pointer, what a call does is the default: no slot, and the argument and the
result as they are. -/
theorem copyRules_unmarked (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)
    [MonadMemory N (unitsOf lay) m] {as : List Attr} {t : Ty}
    (h : ∀ n, t = .ptr n → copyMarked as = false) :
    slotRule (m := m) lay ρ L as t = pure none ∧
      (∀ x : ⟦t⟧, byvalRule (m := m) lay ρ L as t x = pure x) ∧
      ∀ (slot : Option ⟦t⟧) (x : ⟦t⟧), sretRule (m := m) lay ρ L as t slot x = pure x := by
  cases t with
  | ptr n =>
    have hm := h n rfl
    simp only [copyMarked, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hm
    refine ⟨by simp only [slotRule, hm.2], fun x => by simp only [byvalRule, hm.1],
      fun slot x => ?_⟩
    cases slot <;> simp only [sretRule, hm.2]
  | int _ | float _ _ => exact ⟨rfl, fun _ => rfl, fun slot x => by cases slot <;> rfl⟩

end Koan.Core
