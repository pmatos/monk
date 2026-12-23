import KoanTest.LawfulRefine

/-!
Replacing a callee's body in `CoreProbe`, the sum of the core and the probe
dialect of `KoanTest.LawfulRefine`, split from that file by subject. With
memory, under a bound on the new callee's runs (`coreProbe_memReplaceBody`),
and with no bound for a callee with finitely many argument vectors that
touches no memory (`coreProbe_replaceBody`), for a module none of whose
functions holds a marker of a copy (#53): the sum's places are the core's,
which do the default there, and the probe's, which do it everywhere.
-/

namespace KoanTest

open Koan

/-- The extension is checked against the core's ordinary interpreter, as in
`KoanTest.LawfulRefine`. -/
local instance : DialectMemDenote CoreDialect := Core.ordinaryMemory
local instance : LawfulDialectMonotone CoreDialect := Core.ordinary_lawfulMonotone

/-- The probe side of `CoreProbe` does the default at the places of a
signature: it names no hook. -/
theorem probe_memHooksDefault : MemHooksDefault (CoreDialect.over (Ext Probe.Op)) :=
  fun lay ρ L => by
    letI := DialectMemDenote.denoteAt (d := CoreDialect.over (Ext Probe.Op)) lay ρ L
    refine ⟨fun _ t => ?_, fun _ t _ => ?_, fun _ t _ _ => ?_⟩ <;> cases t <;>
      first | rfl | exact funext fun S => SetM.pure_bind _ fun b => (pure (b, S) : SetM _)

/-- A call of `CoreProbe` is monotone with memory at the places of a
signature: the core's copies are, and the probe side does the default. -/
theorem coreProbe_memHooksMonotone : MemHooksMonotone CoreProbe :=
  Dialect.sum.memHooksMonotone Core.ordinary_memHooksMonotone
    (MemHooksMonotone.of_default probe_memHooksDefault)

/-- A call of `CoreProbe` does the default at the places of each function of
a list none of whose functions holds a marker of a copy. -/
theorem coreProbe_memHooksDefaultOn {fs : List (Func CoreProbe)}
    (h : ∀ g ∈ fs, Core.copyFree g = true) : MemHooksDefaultOn fs := by
  intro N _ lay ρ L g hg
  letI := Core.ordinaryMemory.denoteAt lay
    (ρ ∘ DialectMemOver.ofBase (base := CoreDialect) (e := Ext Probe.Op)) L
  letI := DialectMemDenote.denoteAt (d := CoreDialect.over (Ext Probe.Op)) lay ρ L
  have u := fun {as : List Attr} {t : Core.Ty} =>
    Core.copyRules_unmarked (m := StateT (Memory.Memories N (unitsOf lay)) SetM) lay
      (ρ ∘ DialectMemOver.ofBase (base := CoreDialect) (e := Ext Probe.Op)) L (as := as) (t := t)
  exact Dialect.sum.hooksDefaultAt (base := CoreDialect) (e := Ext Probe.Op)
    ⟨fun as ha t => ⟨(u fun _ _ => Core.copyFree_result (h g hg) ha).1,
        (u fun _ _ => Core.copyFree_result (h g hg) ha).2.2⟩,
      fun as ha t x => (u fun _ _ => Core.copyFree_param (h g hg) ha).2.1 x⟩
    (probe_memHooksDefault lay ρ L)

/-- What a call of `CoreProbe` does at a place that declares no memory
ignores the memories. -/
theorem coreProbe_placesIgnoreMemory {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : DialectEffects.Mem CoreProbe → N) (L : RunItems) :
    letI := DialectMemDenote.denoteAt (d := CoreProbe) lay ρ L
    PlacesIgnoreMemory CoreProbe N (unitsOf lay) :=
  Dialect.sum.placesIgnoreMemory lay ρ L (Core.ordinary_placesIgnoreMemory lay _ L)
    (PlacesIgnoreMemory.of_memHooksDefault probe_memHooksDefault lay ρ L)

/-- Congruence in the callee, with memory, for every valid module of
`CoreProbe` and a callee with no pointer parameter that reaches no memory
before or after, wherever a run names the sum's memories, by the
lawful class alone, with no bound, whatever the new body. The core's
congruence kept this form, by the human's ruling on pmatos/funk#373, until pmatos/funk#214 gave
it one that asks no finitely many argument vectors. -/
theorem coreProbe_replaceBody {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : DialectEffects.Mem CoreProbe → N) (L : RunItems) {M : Module CoreProbe} (hM : M.Valid)
    {g : Func CoreProbe} (hg : g ∈ M.funcs) (hfin : ∀ t ∈ g.params.map (·.2), Finite t)
    (b : Region CoreProbe) (hU : ∀ g' ∈ M.funcs, Core.copyFree g' = true)
    (hold : M.table.ReachesNoMemory g.name)
    (hmem : (M.replaceBody g.name b).table.ReachesNoMemory g.name)
    (h : g.memRuns lay ρ L M ⊑ (g.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b))
    {f : Func CoreProbe} (hf : f ∈ M.funcs) :
    f.memRuns lay ρ L M ⊑ (f.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b) :=
  Func.memRuns_replaceBody_isRefinedBy_of_memRuns lay ρ
    L coreProbe_memHooksMonotone (coreProbe_memHooksDefaultOn hU)
    (coreProbe_placesIgnoreMemory lay ρ L)
    (Dialect.sum.isRefinedBy_refl (e := Ext Probe.Op) Core.Ty.isRefinedBy_refl
      fun {t} => Empty.elim t)
    (Dialect.sum.isRefinedBy_trans (e := Ext Probe.Op) Core.Ty.isRefinedBy_trans
      fun {t} => Empty.elim t)
    (coreProbe_opsIgnoreMemory lay ρ L) hM hg b ⟨argVectors _ hfin, mem_argVectors hfin⟩ hold hmem
    h hf

/-- Congruence in the callee, with memory, for every valid module of
`CoreProbe`, wherever a run names the sum's memories, by the class of
monotonicity with memory alone, when the new callee's runs from given
memories refine the old one's and are bounded. -/
theorem coreProbe_memReplaceBody {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : DialectEffects.Mem CoreProbe → N) (L : RunItems) {M : Module CoreProbe} (hM : M.Valid)
    {g : Func CoreProbe} (hg : g ∈ M.funcs) (b : Region CoreProbe)
    (hU : ∀ g' ∈ M.funcs, Core.copyFree g' = true)
    (hbound : letI := DialectMemDenote.denoteAt (d := CoreProbe) lay ρ L
      ∃ B, ((g.replaceBody g.name b).memRunsFrom (Mem := N) (unit := unitsOf lay)
        (M.replaceBody g.name b)).BoundedBy B)
    (h : letI := DialectMemDenote.denoteAt (d := CoreProbe) lay ρ L;
      g.memRunsFrom (Mem := N) (unit := unitsOf lay) M ⊑
        (g.replaceBody g.name b).memRunsFrom (Mem := N) (unit := unitsOf lay)
          (M.replaceBody g.name b))
    {f : Func CoreProbe} (hf : f ∈ M.funcs) :
    f.memRuns lay ρ L M ⊑ (f.replaceBody g.name b).memRuns lay ρ L (M.replaceBody g.name b) :=
  (Func.memRuns_replaceBody_isRefinedBy_of_bound lay ρ L coreProbe_memHooksMonotone
      (coreProbe_memHooksDefaultOn hU)
    (Dialect.sum.isRefinedBy_refl (e := Ext Probe.Op) Core.Ty.isRefinedBy_refl
      fun {t} => Empty.elim t)
    (Dialect.sum.isRefinedBy_trans (e := Ext Probe.Op) Core.Ty.isRefinedBy_trans
      fun {t} => Empty.elim t)
    hM hg b hbound h hf).2

/-! # Axioms -/

/-- info: 'KoanTest.coreProbe_replaceBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.coreProbe_replaceBody

/-- info: 'KoanTest.coreProbe_memReplaceBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.coreProbe_memReplaceBody

end KoanTest
