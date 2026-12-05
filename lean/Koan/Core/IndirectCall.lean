import Koan.Core.FuncAddr

/-!
# Resolving the callee of an indirect call

The first operand supplies the pointer. The run supplies its own table of
function allocations and tests the selected name against the argument and
result types at this call site. Only offset zero addresses a function entry.
A run looks functions up by the ids that placement gives them, which differ
from their ids in numbered memory 0 when the run names another number by
the same memory (`RunItems.placeFunctions`).
-/

namespace Koan

open Memory

/-- The allocation of numbered memory `n` that placement by `ρ` gives the
id `id`, walking the starts as `StartAlloc.placedId` does: `next` is the
next id of the run memory, `raw` the next allocation of number `n`. An id
that placement gives a start of another number is `none`. -/
def StartAlloc.unplace {N : Type} [DecidableEq N] (ρ : Nat → N) (n : Nat) (id : AllocId) :
    List StartAlloc → Nat → Nat → Option AllocId
  | [], next, raw => if next ≤ id then some (raw + (id - next)) else none
  | s :: ss, next, raw =>
    if s.mem = n then
      if id = next then some raw else unplace ρ n id ss (next + 1) (raw + 1)
    else if ρ s.mem = ρ n then
      if id = next then none else unplace ρ n id ss (next + 1) raw
    else unplace ρ n id ss next raw

theorem StartAlloc.placedId_place_ge {N : Type} [DecidableEq N] (ρ : Nat → N) (n : Nat) :
    ∀ (ss : List StartAlloc) (rem next : Nat),
      next + rem ≤ StartAlloc.placedId.place ρ n ss rem next
  | [], rem, next => by
    rw [show StartAlloc.placedId.place ρ n [] rem next = next + rem from rfl]
    exact Nat.le_refl _
  | s :: ss, rem, next => by
    by_cases hm : s.mem = n
    · cases rem with
      | zero => simp [StartAlloc.placedId.place, hm]
      | succ k =>
        have := placedId_place_ge ρ n ss k (next + 1)
        have hp : StartAlloc.placedId.place ρ n (s :: ss) (k + 1) next =
            StartAlloc.placedId.place ρ n ss k (next + 1) := by
          simp [StartAlloc.placedId.place, hm]
        rw [hp]
        omega
    · by_cases hr : ρ s.mem = ρ n
      · have := placedId_place_ge ρ n ss rem (next + 1)
        have hp : StartAlloc.placedId.place ρ n (s :: ss) rem next =
            StartAlloc.placedId.place ρ n ss rem (next + 1) := by
          simp [StartAlloc.placedId.place, hm, hr]
        rw [hp]
        omega
      · have := placedId_place_ge ρ n ss rem next
        have hp : StartAlloc.placedId.place ρ n (s :: ss) rem next =
            StartAlloc.placedId.place ρ n ss rem next := by
          simp [StartAlloc.placedId.place, hm, hr]
        rw [hp]
        exact this

theorem StartAlloc.unplace_place {N : Type} [DecidableEq N] (ρ : Nat → N) (n : Nat) :
    ∀ (ss : List StartAlloc) (rem next raw : Nat),
      unplace ρ n (StartAlloc.placedId.place ρ n ss rem next) ss next raw = some (raw + rem)
  | [], rem, next, raw => by
    rw [show StartAlloc.placedId.place ρ n [] rem next = next + rem from rfl]
    simp [unplace]
  | s :: ss, rem, next, raw => by
    have hbound := placedId_place_ge ρ n ss
    by_cases hm : s.mem = n
    · cases rem with
      | zero => simp [StartAlloc.placedId.place, unplace, hm]
      | succ k =>
        have h1 := hbound k (next + 1)
        have hp : StartAlloc.placedId.place ρ n (s :: ss) (k + 1) next =
            StartAlloc.placedId.place ρ n ss k (next + 1) := by
          simp [StartAlloc.placedId.place, hm]
        rw [hp]
        have hne : StartAlloc.placedId.place ρ n ss k (next + 1) ≠ next := by omega
        simp only [unplace, hm, hne, ite_true, ite_false]
        rw [unplace_place ρ n ss k (next + 1) (raw + 1)]
        congr 1
        omega
    · by_cases hr : ρ s.mem = ρ n
      · have h1 := hbound rem (next + 1)
        have hp : StartAlloc.placedId.place ρ n (s :: ss) rem next =
            StartAlloc.placedId.place ρ n ss rem (next + 1) := by
          simp [StartAlloc.placedId.place, hm, hr]
        rw [hp]
        have hne : StartAlloc.placedId.place ρ n ss rem (next + 1) ≠ next := by omega
        simp only [unplace, hm, hr, hne, ite_true, ite_false]
        exact unplace_place ρ n ss rem (next + 1) raw
      · have hp : StartAlloc.placedId.place ρ n (s :: ss) rem next =
            StartAlloc.placedId.place ρ n ss rem next := by
          simp [StartAlloc.placedId.place, hm, hr]
        rw [hp]
        simp only [unplace, hm, hr, ite_false]
        exact unplace_place ρ n ss rem next raw

/-- Placement can be undone: the allocation that `StartAlloc.placedId`
places at an id is the one that id came from. -/
theorem StartAlloc.unplace_placedId {N : Type} [DecidableEq N] (ρ : Nat → N)
    (starts : List StartAlloc) (n : Nat) (a : AllocId) :
    unplace ρ n (StartAlloc.placedId ρ starts n a) starts 0 0 = some a := by
  have := unplace_place ρ n starts a 0 0
  simpa [StartAlloc.placedId] using this

/-- The items `L` whose callable symbols are looked up by their placed ids in the
run memory that `ρ` names numbered memory 0, the ids `RunItems.funcAt`
gives. -/
def RunItems.placeFunctions {N : Type} [DecidableEq N] (L : RunItems) (ρ : Nat → N) : RunItems :=
  { L with functionAt? := fun id => (StartAlloc.unplace ρ 0 id L.starts 0 0).bind L.functionAt? }

end Koan

namespace Koan.Core

open Memory

/-- The selected function, or the reason the call has immediate UB. -/
def indirectTarget (L : RunItems) (callable : Name → Bool) : PoisonOr Pointer → Except String Name
  | .poison => .error "indirect call through poison"
  | .value ⟨none, _⟩ => .error "indirect call through a pointer with no provenance"
  | .value ⟨some id, off⟩ =>
    if off != 0 then .error "indirect call through a nonzero offset"
    else match L.functionAt? id with
      | none => .error "indirect call through a non-function allocation"
      | some name => if callable name then .ok name else .error "indirect call signature mismatch"

/-- Every successful pick passed the run's signature test. -/
theorem callable_of_indirectTarget {L : RunItems} {ok : Name → Bool} {p : PoisonOr Pointer}
    {s : Name} (h : indirectTarget L ok p = .ok s) : ok s = true := by
  unfold indirectTarget at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h
  assumption

/-- A successful pick survives a refinement of the selector and an
extension of the set of compatible symbols. -/
theorem indirectTarget_mono {L : RunItems} {ok ok' : Name → Bool}
    (extendsOk : ∀ s, ok s = true → ok' s = true)
    {p q : PoisonOr Pointer} (hp : p.IsRefinedBy q) {s : Name}
    (h : indirectTarget L ok p = .ok s) : indirectTarget L ok' q = .ok s := by
  cases p with
  | poison => cases h
  | value p =>
    cases q with
    | poison => cases hp
    | value q =>
      change p = q at hp
      subst q
      rcases p with ⟨_ | id, off⟩
      · cases h
      · by_cases hz : off = 0
        · subst off
          cases hn : L.functionAt? id with
          | none => simp [indirectTarget, hn] at h
          | some name =>
            by_cases hc : ok name = true
            · simp [indirectTarget, hn, hc] at h
              subst s
              simp [indirectTarget, hn, extendsOk name hc]
            · simp [indirectTarget, hn, hc] at h
        · simp [indirectTarget, hz] at h

/-- A function address and a compatible call signature select exactly the
function of that address, under every naming `ρ` of the run's memories,
including one that names several memory numbers by one memory. -/
theorem indirectTarget_funcAt [DialectValidation CoreDialect] {N : Type} [DecidableEq N]
    (ρ : Nat → N) (l : DataLayout) (t : SymbolTable CoreDialect) (name : Name)
    {id : AllocId} (h : (RunItems.ofTable l t).funcAt ρ name = some id)
    (callable : Name → Bool) (hc : callable name = true) :
    indirectTarget ((RunItems.ofTable l t).placeFunctions ρ) callable
      (.value (funcAddrValue 0 (some id))) = .ok name := by
  unfold RunItems.funcAt at h
  cases hf : (RunItems.ofTable l t).func? name with
  | none => simp [hf] at h
  | some raw =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    subst h
    simp [indirectTarget, funcAddrValue, RunItems.placeFunctions, StartAlloc.unplace_placedId,
      RunItems.ofTable_functionAt l t name hf, hc]

end Koan.Core
