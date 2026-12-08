import Koan.Execution.MemoryTotal
import Koan.Sum.EffectLaws
import Koan.Execution.MemoryFinite
import Koan.Execution.MemoryFree
import Koan.Execution.Morphism

/-!
# Runs of a sum, op by op

Five facts that a run of a sum needs of its ops, each from the same fact of
its two sides, where a run names each memory of the base as the sum does:

* a base op tied to the set monad, which runs by its rule in the set monad
  and keeps the memories, is tied in the sum (`Dialect.sum.opLiftsSetM_inl`),
  since mapping its results to the sum's types commutes with the lift;
* a base op whose exit is tied has a tied exit in the sum
  (`Dialect.sum.opExitLiftsSetM_inl`), since its exit there is its own;
* the sum's ops have finitely many outcomes with memory when each side's do
  (`Dialect.sum.opsFinite`), since mapping the results keeps how many there
  are;
* the sum's ops ignore the memories where they touch none when each side's
  do (`Dialect.sum.opsIgnoreMemory`), since a base op's effects in the sum
  are its own with its memories renamed, and mapping the results keeps a
  computation that ignores the memories;
* a monad morphism that maps each side's semantics in one monad to its
  semantics in another maps the sum's (`Dialect.sum.mapsDenote`), since a
  morphism keeps `map`. So the tree of a run of the sum, which the modes
  walk, has the sum's run as its set when each side's tree has its side's.
-/

namespace Koan

namespace Dialect.sum

open Memory

variable {base e : Dialect} [TyDenote base.Ty] [TyDenote e.Ty]
  [DialectSignature base] [DialectSignature (base.over e)]

/-- A monad morphism that maps each side's semantics maps the sum's: a base
op's results are mapped to the sum's types, and a morphism keeps `map`. -/
theorem mapsDenote {m n : Type → Type} [Monad m] [Monad n] (φ : MonadMorphism m n)
    [DialectDenote base m] [DialectDenote base n] [DialectDenote (base.over e) m]
    [DialectDenote (base.over e) n] (h₁ : φ.MapsDenote (d := base))
    (h₂ : φ.MapsDenote (d := base.over e)) : φ.MapsDenote (d := base ⊞ e) where
  denote
    | .inl o, _ => (φ.map_map _ _).trans (congrArg _ (h₁.denote o _))
    | .inr o, args => h₂.denote o args
  exit
    | .inl o, _ => h₁.exit o _
    | .inr o, args => h₂.exit o args
  pick
    | .inl o, ok, _ => h₁.pick o ok _
    | .inr o, ok, args => h₂.pick o ok args
  resultSlot
    | as, .inl t => h₁.resultSlot as t
    | as, .inr t => h₂.resultSlot as (.inr t)
  enterArg
    | as, .inl t, x => h₁.enterArg as t x
    | as, .inr t, x => h₂.enterArg as (.inr t) x
  leaveResult
    | as, .inl t, slot, x => h₁.leaveResult as t slot x
    | as, .inr t, slot, x => h₂.leaveResult as (.inr t) slot x

/-- A sum's calls do the default at the places of a signature when each
side's do. -/
theorem hooksDefault {m : Type → Type} [Monad m] [DialectDenote base m]
    [DialectDenote (base.over e) m] (h₁ : HooksDefault base m) (h₂ : HooksDefault (base.over e) m) :
    HooksDefault (base ⊞ e) m where
  resultSlot
    | as, .inl t => h₁.resultSlot as t
    | as, .inr t => h₂.resultSlot as (.inr t)
  enterArg
    | as, .inl t, x => h₁.enterArg as t x
    | as, .inr t, x => h₂.enterArg as (.inr t) x
  leaveResult
    | as, .inl t, slot, x => h₁.leaveResult as t slot x
    | as, .inr t, slot, x => h₂.leaveResult as (.inr t) slot x

variable [DialectEffects base] [DialectEffects (base.over e)] [DialectMemOver base e]
  [DialectMemDenote base] [DialectMemDenote (base.over e)]

/-- A base op tied to the set monad in the base is tied in the sum. -/
theorem opLiftsSetM_inl [DialectDenote base SetM] [DialectDenote (base.over e) SetM]
    {o : base.Op} (h : OpLiftsSetM o) : OpLiftsSetM (d := base ⊞ e) (.inl o) :=
  fun lay ρ L _ =>
    ⟨(congrArg (HVector.toSum <$> ·) (h lay (ρ ∘ DialectMemOver.ofBase) L _).1).trans
        ((MonadMorphism.liftState SetM _).map_map _ _).symm,
      (h lay (ρ ∘ DialectMemOver.ofBase) L _).2.1, (h lay (ρ ∘ DialectMemOver.ofBase) L _).2.2⟩

/-- A sum's calls do the default at the places of a signature, wherever a
run names its memories, when each side's do. -/
theorem memHooksDefault (h₁ : MemHooksDefault base) (h₂ : MemHooksDefault (base.over e)) :
    MemHooksDefault (base ⊞ e) := fun lay ρ L =>
  letI := DialectMemDenote.denoteAt (d := base) lay (ρ ∘ DialectMemOver.ofBase) L
  letI := DialectMemDenote.denoteAt (d := base.over e) lay ρ L
  hooksDefault (h₁ lay (ρ ∘ DialectMemOver.ofBase) L) (h₂ lay ρ L)

/-- A base op whose exit is tied has its exit tied in the sum, where its
exit is its own. -/
theorem opExitLiftsSetM_inl [DialectDenote base SetM] [DialectDenote (base.over e) SetM]
    {o : base.Op} (h : OpExitLiftsSetM o) : OpExitLiftsSetM (d := base ⊞ e) (.inl o) :=
  fun lay ρ L _ => h lay (ρ ∘ DialectMemOver.ofBase) L _

/-- Mapping the results of a computation keeps finitely many outcomes. -/
theorem _root_.Koan.FinitelyMany.map {σ α β : Type} (f : α → β) {c : StateT σ SetM α}
    (h : FinitelyMany c) : FinitelyMany (f <$> c) := fun S => by
  obtain ⟨L, hL⟩ := h S
  refine ⟨L.map fun p => (f p.1, p.2), fun x hx => ?_⟩
  rcases (SetM.stateMap_apply f c S _).1 hx with ⟨a, S', ha, he⟩ | ⟨_, _, he⟩
  · cases he
    exact List.mem_map.2 ⟨_, hL _ ha, rfl⟩
  · cases he

variable [DialectCall base] [DialectCall (base.over e)] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (ρ : DialectEffects.Mem (base ⊞ e) → N) (L : RunItems)

/-- The sum's ops have finitely many outcomes with memory when the base's
do, where the run names each memory of the base as the sum does, and `e`'s
do. -/
theorem opsFinite
    (h₁ : letI := DialectMemDenote.denoteAt (d := base) lay (ρ ∘ DialectMemOver.ofBase) L
      OpsFinite base N (unitsOf lay))
    (h₂ : letI := DialectMemDenote.denoteAt (d := base.over e) lay ρ L
      OpsFinite (base.over e) N (unitsOf lay)) :
    letI := DialectMemDenote.denoteAt (d := base ⊞ e) lay ρ L
    OpsFinite (base ⊞ e) N (unitsOf lay) :=
  ⟨fun
    | .inl o, hc, args =>
      ⟨fun ht => FinitelyMany.map _ ((h₁.1 o hc (HVector.ofSum args)).1 ht),
        (h₁.1 o hc (HVector.ofSum args)).2⟩
    | .inr o, hc, args => h₂.1 o hc args,
   fun
    | .inl o, hc, ok, args => h₁.2.1 o hc ok (HVector.ofSum args)
    | .inr o, hc, ok, args => h₂.2.1 o hc ok args,
   fun | as, .inl t => h₁.2.2.1 as t | as, .inr t => h₂.2.2.1 as (.inr t),
   fun | as, .inl t, x => h₁.2.2.2.1 as t x | as, .inr t, x => h₂.2.2.2.1 as (.inr t) x,
   fun
    | as, .inl t, slot, x => h₁.2.2.2.2 as t slot x
    | as, .inr t, slot, x => h₂.2.2.2.2 as (.inr t) slot x⟩

/-- The sum's ops ignore the memories where they touch none when the base's
do, where the run names each memory of the base as the sum does, and `e`'s
do. -/
theorem opsIgnoreMemory
    (h₁ : letI := DialectMemDenote.denoteAt (d := base) lay (ρ ∘ DialectMemOver.ofBase) L
      OpsIgnoreMemory base N (unitsOf lay))
    (h₂ : letI := DialectMemDenote.denoteAt (d := base.over e) lay ρ L
      OpsIgnoreMemory (base.over e) N (unitsOf lay)) :
    letI := DialectMemDenote.denoteAt (d := base ⊞ e) lay ρ L
    OpsIgnoreMemory (base ⊞ e) N (unitsOf lay) :=
  ⟨fun
    | .inl o, hc, ht, args =>
      have h := h₁.1 o hc ht.of_map (HVector.ofSum args)
      ⟨fun hn => IgnoresMemory.map _ (h.1 hn), h.2⟩
    | .inr o, hc, ht, args => h₂.1 o hc ht args,
   fun
    | .inl o, hc, ht, ok, args => h₁.2 o hc ht.of_map ok (HVector.ofSum args)
    | .inr o, hc, ht, ok, args => h₂.2 o hc ht ok args⟩

end Dialect.sum

end Koan
