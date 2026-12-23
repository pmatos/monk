import Koan.Core.CallCopyLaws
import Koan.Core.MemRules
import Koan.Execution.MemoryOpRefine
import Koan.Execution.PlaceEffects

/-!
# Functions with no copy marker

The core's copies act only at the places that a `byval(@L)` or `sret(@L)`
marker names (#53, stage 4). At a function none of whose places holds such
a marker (`Core.copyFree`), what a call does is the default: no slot, and
each argument and result as it is, whatever the way of computing that runs
the core's rules with memory (`Core.hooksDefaultAt_of_copyFree`). So the
core does the default with memory at the places of every function of a
module none of whose functions holds a marker (`Core.memHooksDefaultOn`).

Where a tail call may reach a black box, the run theorems ask for this,
until #293 lets a black box speak of a tail call: a black box speaks only
of whole calls, and a chain of tail calls gives its results at the places
of the function whose call began it.
-/

namespace Koan.Core

open Memory

/-- A function holds no marker of a copy at any of its places, in the core or
in a dialect that keeps the core's markers. -/
def copyFree {d : Dialect} (g : Func d) : Bool :=
  !(g.paramAttrsAll.any copyMarked || g.resultAttrsAll.any copyMarked)

/-- A function with no marker holds none at a parameter's places. -/
theorem copyFree_param {d : Dialect} {g : Func d} (h : copyFree g = true) {as : List Attr}
    (ha : as ∈ g.paramAttrsAll) : copyMarked as = false := by
  simp only [copyFree, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
    List.any_eq_false] at h
  simpa using h.1 as ha

/-- A function with no marker holds none at a result's places. -/
theorem copyFree_result {d : Dialect} {g : Func d} (h : copyFree g = true) {as : List Attr}
    (ha : as ∈ g.resultAttrsAll) : copyMarked as = false := by
  simp only [copyFree, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
    List.any_eq_false] at h
  simpa using h.2 as ha

/-- A place with no marker of a copy declares no effect. -/
theorem noEffects_of_unmarked {as : List Attr} (h : copyMarked as = false) (t : Ty) :
    Koan.placeEffects (d := CoreDialect) as t = {} := by
  show placeEffects as t = {}
  cases t <;> simp [placeEffects, h]

/-- A function with no marker of a copy declares no effect at its places:
its signature effects are none. -/
theorem signatureEffects_of_copyFree {g : Func CoreDialect} (h : copyFree g = true) :
    g.signatureEffects = {} :=
  Func.signatureEffects_of_empty (d := CoreDialect)
    (fun _ ha t => noEffects_of_unmarked (copyFree_param h ha) t)
    (fun _ ha t => noEffects_of_unmarked (copyFree_result h ha) t)

variable {N : Type} [DecidableEq N] {m : Type → Type} [Monad m] [MonadChoice m] [MonadUB m]

/-- What a call does is the default at the places of a function with no
marker of a copy, in every way of computing that runs the core's rules with
memory. -/
theorem hooksDefaultAt_of_copyFree (lay : N → MemLayout) (ρ : Mem → N) (L : RunItems)
    [MonadMemory N (unitsOf lay) m] (z : {α : Type} → Op → m α) {g : Func CoreDialect}
    (h : copyFree g = true) :
    letI := memDenoteIn (m := m) lay ρ L z
    g.HooksDefaultAt m :=
  letI := memDenoteIn (m := m) lay ρ L z
  { resultSlot := fun _ ha t =>
      (copyRules_unmarked (m := m) lay ρ L (t := t) fun _ _ => copyFree_result h ha).1
    enterArg := fun _ ha t x =>
      (copyRules_unmarked (m := m) lay ρ L (t := t) fun _ _ => copyFree_param h ha).2.1 x
    leaveResult := fun _ ha t s x =>
      (copyRules_unmarked (m := m) lay ρ L (t := t) fun _ _ => copyFree_result h ha).2.2 s x }

end Koan.Core

namespace Koan

open Core Memory

/-- The core does the default with memory at the places of each function of
a list none of whose functions holds a marker of a copy, wherever a run
names the core's memories. -/
theorem Core.memHooksDefaultOn {fs : List (Func CoreDialect)}
    (h : ∀ g ∈ fs, copyFree g = true) : MemHooksDefaultOn fs := fun lay ρ L g hg => by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  have u := fun {as : List Attr} {t : Ty} =>
    copyRules_unmarked (m := StateT (Memories _ (unitsOf lay)) SetM) lay ρ L (as := as) (t := t)
  exact ⟨fun as ha t => (u fun _ _ => copyFree_result (h g hg) ha).1,
    fun as ha t x => (u fun _ _ => copyFree_param (h g hg) ha).2.1 x,
    fun as ha t s x => (u fun _ _ => copyFree_result (h g hg) ha).2.2 s x⟩

end Koan
