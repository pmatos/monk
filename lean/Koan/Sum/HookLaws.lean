import Koan.Sum.Trace
import Koan.Sum.RunLaws
import Koan.Sum.MonotoneLaws
import Koan.Execution.PlaceCalls
import Koan.Execution.TraceHooksLift

/-!
# What a sum's calls do at the places of a signature

A sum runs a place of a base type by the base's rule and a place of a type
of the extension by the extension's (#53). So the facts that the run
theorems ask of the hooks of a sum follow from the same facts of its two
sides, where the run names each memory of the base as the sum does:

* what a call does at a place that declares no memory ignores the memories
  (`Dialect.sum.placesIgnoreMemory`), since a base place's effects in the
  sum are its own with its memories renamed;
* its places are sound in their effects (`Dialect.sum.lawfulPlaces`);
* the hooks are monotone with memory (`Dialect.sum.memHooksMonotone`);
* the hooks in the traced layer are the rules with memory, lifted
  (`Dialect.sum.traceHooksLift`), since mapping the acts of a lift changes
  nothing;
* the hooks do the default at the places of a function where each side's
  do at the places of its types (`Dialect.sum.hooksDefaultAt`).
-/

namespace Koan

namespace Dialect.sum

open Memory

variable {base e : Dialect} [TyDenote base.Ty] [TyDenote e.Ty]
  [DialectSignature base] [DialectSignature (base.over e)]

/-- A sum's hooks do the default at the places of a function when the base's
do at its places of base types and the extension's at its places of the
extension's types. -/
theorem hooksDefaultAt {m : Type → Type} [Monad m] [DialectDenote base m]
    [DialectDenote (base.over e) m] {g : Func (base ⊞ e)}
    (h₁ : (∀ as ∈ g.resultAttrsAll, ∀ t,
        DialectDenote.resultSlot (d := base) (m := m) as t = pure none ∧
          ∀ s x, DialectDenote.leaveResult (d := base) (m := m) as t s x = pure x) ∧
      ∀ as ∈ g.paramAttrsAll, ∀ t x, DialectDenote.enterArg (d := base) (m := m) as t x = pure x)
    (h₂ : HooksDefault (base.over e) m) :
    g.HooksDefaultAt m where
  resultSlot
    | as, ha, .inl t => (h₁.1 as ha t).1
    | as, _, .inr t => h₂.resultSlot as (.inr t)
  enterArg
    | as, ha, .inl t, x => h₁.2 as ha t x
    | as, _, .inr t, x => h₂.enterArg as (.inr t) x
  leaveResult
    | as, ha, .inl t, s, x => (h₁.1 as ha t).2 s x
    | as, _, .inr t, s, x => h₂.leaveResult as (.inr t) s x

variable [DialectEffects base] [DialectEffects (base.over e)] [DialectMemOver base e]
  [DialectMemDenote base] [DialectMemDenote (base.over e)] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (ρ : DialectEffects.Mem (base ⊞ e) → N) (L : RunItems)

/-- What a sum's call does at a place that declares no memory ignores the
memories when each side's does. -/
theorem placesIgnoreMemory
    (h₁ : letI := DialectMemDenote.denoteAt (d := base) lay (ρ ∘ DialectMemOver.ofBase) L
      PlacesIgnoreMemory base N (unitsOf lay))
    (h₂ : letI := DialectMemDenote.denoteAt (d := base.over e) lay ρ L
      PlacesIgnoreMemory (base.over e) N (unitsOf lay)) :
    letI := DialectMemDenote.denoteAt (d := base ⊞ e) lay ρ L
    PlacesIgnoreMemory (base ⊞ e) N (unitsOf lay)
  | as, .inl t, ht => h₁ as t ht.of_map
  | as, .inr t, ht => h₂ as (.inr t) ht

variable [TyPoison base.Ty] [TyPoison e.Ty] in
/-- A sum's places are sound in their effects when each side's are: a base
place's effects in the sum are its own with its memories renamed. -/
theorem lawfulPlaces
    (h₁ : letI := DialectMemDenote.denoteAt (d := base) lay (ρ ∘ DialectMemOver.ofBase) L
      LawfulDialectPlaces base N (unitsOf lay))
    (h₂ : letI := DialectMemDenote.denoteAt (d := base.over e) lay ρ L
      LawfulDialectPlaces (base.over e) N (unitsOf lay)) :
    letI := DialectMemDenote.denoteAt (d := base ⊞ e) lay ρ L
    LawfulDialectPlaces (base ⊞ e) N (unitsOf lay) := by
  letI := DialectMemDenote.denoteAt (d := base ⊞ e) lay ρ L
  exact ⟨fun | as, .inl t, ht => h₁.neverUB as t ht | as, .inr t, ht => h₂.neverUB as (.inr t) ht,
    fun | as, .inl t, ht => h₁.noPoison as t ht | as, .inr t, ht => h₂.noPoison as (.inr t) ht⟩

omit [DecidableEq N] in
variable [TyRefinement base.Ty] [TyRefinement e.Ty] in
/-- A sum's calls are monotone with memory at the places of a signature when
each side's are. -/
theorem memHooksMonotone (h₁ : MemHooksMonotone base) (h₂ : MemHooksMonotone (base.over e)) :
    MemHooksMonotone (base ⊞ e) := fun lay ρ L =>
  have hb := h₁ lay (ρ ∘ DialectMemOver.ofBase) L
  have he := h₂ lay ρ L
  ⟨fun | as, .inl t => hb.1 as t | as, .inr t => he.1 as (.inr t),
    fun | as, .inl t, x, x', hx => hb.2.1 as t x x' hx
        | as, .inr t, x, x', hx => he.2.1 as (.inr t) x x' hx,
    fun | as, .inl t, s, x, x', hx => hb.2.2 as t s x x' hx
        | as, .inr t, s, x, x', hx => he.2.2 as (.inr t) s x x' hx⟩

variable [DialectTrace base] [DialectTrace (base.over e)]

/-- A sum's hooks in the traced layer are its rules with memory, lifted,
when each side's are. -/
theorem traceHooksLift (h₁ : TraceHooksLift base) (h₂ : TraceHooksLift (base.over e)) :
    TraceHooksLift (base ⊞ e) := fun lay ρ L => by
  letI := DialectMemDenote.denoteAt (d := base) lay (ρ ∘ DialectMemOver.ofBase) L
  letI := DialectTrace.traceAt (d := base) lay (ρ ∘ DialectMemOver.ofBase) L
  letI := DialectMemDenote.denoteAt (d := base.over e) lay ρ L
  letI := DialectTrace.traceAt (d := base.over e) lay ρ L
  have hb := h₁ lay (ρ ∘ DialectMemOver.ofBase) L
  have he := h₂ lay ρ L
  letI := DialectMemDenote.denoteAt (d := base ⊞ e) lay ρ L
  letI := DialectTrace.traceAt (d := base ⊞ e) lay ρ L
  exact ⟨fun
      | as, .inl t => (congrArg (TraceM.mapActs _) (hb.resultSlot as t)).trans
          (TraceM.mapActs_liftMem _ _)
      | as, .inr t => (congrArg (TraceM.mapActs _) (he.resultSlot as (.inr t))).trans
          (TraceM.mapActs_liftMem _ _),
    fun
      | as, .inl t, x => (congrArg (TraceM.mapActs _) (hb.enterArg as t x)).trans
          (TraceM.mapActs_liftMem _ _)
      | as, .inr t, x => (congrArg (TraceM.mapActs _) (he.enterArg as (.inr t) x)).trans
          (TraceM.mapActs_liftMem _ _),
    fun
      | as, .inl t, s, x => (congrArg (TraceM.mapActs _) (hb.leaveResult as t s x)).trans
          (TraceM.mapActs_liftMem _ _)
      | as, .inr t, s, x => (congrArg (TraceM.mapActs _) (he.leaveResult as (.inr t) s x)).trans
          (TraceM.mapActs_liftMem _ _)⟩

end Dialect.sum

end Koan
