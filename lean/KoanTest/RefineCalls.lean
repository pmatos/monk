import Koan.Core.MemoryCallRefine
import KoanTest.RunsCalls

/-!
Tests of pmatos/funk#20's two function-level refinement theorems, applied to valid
modules with calls and recursion, which shows that their hypotheses can
be met. `KoanTest.RefineCallsSelf` holds the case of a callee replaced by
itself and checks the axioms of their proofs.

* Refined arguments, with memory: `@fact`, which calls itself, on a poison
  argument is refined by `@fact` on `5`; and `@even`, which calls `@odd`,
  which calls it back, on any arguments is refined by itself on refined
  ones.
* Congruence in the callee, with memory, for a callee that touches no
  memory, wherever a run names the core's memories: `@g` divides by zero
  before it calls itself, so it hits UB on every argument, and every body
  refines it. `@count` calls `@g` and itself. With a new body for `@g`,
  which calls `@count` back, the module is still valid, and each of its
  functions is refined by its counterpart: `@count` hits UB in the old
  module and runs out of fuel in the new. No core function reaches memory.
  A second instance, in `KoanTest.RefineCallsSelf`, gives `@odd` its own
  body, in the mutual recursion of `@even` and `@odd`.
* Congruence in the callee from given memories is tested in
  `KoanTest.RefineCallsFrom`.
-/

namespace KoanTest

open Koan Core Example

/-- The arithmetic examples use scalar operations throughout both tables. -/
abbrev ScalarTable (M : Module CoreDialect) : Prop :=
  ∀ f ∈ M.table.funcs, ∀ o ∈ f.allOps, o.op.touchesMemory = false

theorem scalarEntry {M : Module CoreDialect} (scalar : ScalarTable M) {f} (member : f ∈ M.funcs) :
    reachesAssembly M.table f = false := by
  have quiet {g} (hg : g ∈ M.table.funcs) : hasAssembly g = false := by
    apply List.any_eq_false.mpr
    intro o ho selected
    have ordinary := scalar g hg o ho
    cases op : o.op <;> first | solve | simp [op, Op.isAssembly] at selected | simp [op, Op.touchesMemory] at ordinary
  exact (reachesAssembly_eq_false _ _).mpr ⟨quiet member, fun _ _ _ found => quiet (List.mem_of_find?_eq_some found),
    fun _ g hg => quiet hg⟩

theorem scalarReplacement {M : Module CoreDialect} {f g : Func CoreDialect} {b : Region CoreDialect}
    (before : ScalarTable M) (after : ScalarTable (M.replaceBody g.name b))
    (caller : f ∈ M.funcs) (callee : g ∈ M.funcs) : AssemblyFreeReplacement M f g b := by
  have present {x : Func CoreDialect} (h : x ∈ M.funcs) :
      x.replaceBody g.name b ∈ (M.replaceBody g.name b).funcs := by
    rw [Module.funcs_replaceBody]
    exact List.mem_map.mpr ⟨x, h, rfl⟩
  exact ⟨scalarEntry before caller, scalarEntry before callee, scalarEntry after (present caller),
    scalarEntry after (present callee)⟩

/-! # Refined arguments -/

/-- `@fact` on a poison argument is refined by `@fact` on `5`, with memory. -/
theorem fact_args :
    observable (factFn.memRuns recModule.layout.entry id recModule.runItems recModule (.cons
        .poison .nil)) ⊑
      observable (factFn.memRuns recModule.layout.entry id recModule.runItems recModule (.cons
          (.value 5) .nil)) :=
  Core.args_isRefinedBy _ _ _ recModule factFn (scalarEntry (by decide +kernel) (by simp [recModule, Module.funcs])) ⟨trivial, trivial⟩

/-- `@even` on any argument refines itself on a refined one, with memory. -/
theorem even_args {a a' : HVector toType (evenFn.params.map (·.2))}
    (h : a.Forall₂ TyRefinement.IsRefinedBy a') :
    observable (evenFn.memRuns recModule.layout.entry id recModule.runItems recModule a) ⊑
      observable (evenFn.memRuns recModule.layout.entry id recModule.runItems recModule a') :=
  Core.args_isRefinedBy _ _ _ recModule evenFn (scalarEntry (by decide +kernel) (by simp [recModule, Module.funcs])) h

/-! # A callee that always hits UB -/

/-- `@count`: `@g` of `%n` at `0`, and otherwise itself on `%n - 1`. -/
def countFn : Func CoreDialect where
  name := "count"
  params := [("n", i 32)]
  results := [i 32]
  body := ⟨none, [
    ⟨"entry", [], [
      op [("zero", i 32)] (.const 32 0) [] 0,
      op [("z", i 1)] (.icmp .eq 32) ["n", "zero"] 0,
      op [] .condBr ["z"] 0 [⟨"base", []⟩, ⟨"rec", []⟩]]⟩,
    ⟨"base", [], [
      op [("b", i 32)] (.call "g" [i 32] [i 32] []) ["n"] 0,
      op [] (.ret [i 32]) ["b"] 0]⟩,
    ⟨"rec", [], [
      op [("one", i 32)] (.const 32 1) [] 0,
      op [("m", i 32)] (.sub 32 {}) ["n", "one"] 0,
      op [("r", i 32)] (.call "count" [i 32] [i 32] []) ["m"] 0,
      op [] (.ret [i 32]) ["r"] 0]⟩]⟩

/-- `@g`: divides by zero, then calls itself. -/
def gFn : Func CoreDialect where
  name := "g"
  params := [("x", i 32)]
  results := [i 32]
  body := ⟨none, [
    ⟨"entry", [], [
      op [("zero", i 32)] (.const 32 0) [] 0,
      op [("q", i 32)] (.udiv 32 false) ["x", "zero"] 0,
      op [("r", i 32)] (.call "g" [i 32] [i 32] []) ["q"] 0,
      op [] (.ret [i 32]) ["r"] 0]⟩]⟩

/-- The module of `@count` and `@g`. -/
def ubModule : Module CoreDialect := ⟨[], [], [.func countFn, .func gFn], [(0, .unknown)], none⟩

variable {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem CoreDialect → N) (L : RunItems)

/-- A core op that ends a way in the set monad ends that way with memory,
from any memories, which it keeps. -/
theorem memDenote_of {op : CoreDialect.Op} {args : HVector toType (sig (d := CoreDialect) op)}
    {S : Memory.Memories N (unitsOf lay)} {a : HVector toType (returnTypes (d := CoreDialect) op)}
    (h : DialectDenote.denote (m := SetM) (d := CoreDialect) op args (.ok a)) :
    letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
    DialectDenote.denote (m := StateT (Memory.Memories N (unitsOf lay)) SetM) op args S
      (.ok (a, S)) := by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  rw [((Op.liftsSetM op (Op.touchesMemory_false_of_denote h) (Op.readsItems_false_of_denote h))
    lay ρ L args).1]
  exact (SetM.lift_apply _ _ _).2 (.inl ⟨a, h, rfl⟩)

/-- A core op that hits UB in the set monad hits it with memory, from any
memories. -/
theorem memDenote_ub {op : CoreDialect.Op} {args : HVector toType (sig (d := CoreDialect) op)}
    {S : Memory.Memories N (unitsOf lay)} {r : String}
    (h : DialectDenote.denote (m := SetM) (d := CoreDialect) op args (.ub r)) :
    letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
    DialectDenote.denote (m := StateT (Memory.Memories N (unitsOf lay)) SetM) op args S
      (.ub r) := by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  rw [((Op.liftsSetM op (Op.touchesMemory_false_of_denote h) (Op.readsItems_false_of_denote h))
    lay ρ L args).1]
  exact (SetM.lift_apply _ _ _).2 (.inr ⟨r, h, rfl⟩)

/-- `@g` hits UB on every argument with memory, at two steps, wherever a
run names the core's memories. -/
theorem g_ub (a : HVector toType (gFn.params.map (·.2))) :
    ∃ r, (gFn.memRuns lay ρ L ubModule a 2).outcomes (.ub r) := by
  letI := DialectMemDenote.denoteAt (d := CoreDialect) lay ρ L
  match a with
  | .cons v .nil =>
  have hdiv : ∃ r, DialectDenote.denote (m := SetM) (d := CoreDialect) (.udiv 32 false)
      (.cons v (.cons (.value 0) .nil)) (.ub r) := by
    cases v <;> exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hdiv
  refine ⟨r, (Func.memRuns_ub_iff lay ρ L).2 ((Func.memRunsFrom_run (Ev.notStuck_ub r)).2
    ⟨_, Func.enter_ok (f := gFn) rfl rfl (HVector.toDVals_types _), .ub r, ?_, rfl⟩)⟩
  erw [Func.memCall_eq_default (Core.memHooksDefaultOn (fs := [gFn])
      (fun _ hg => by rw [List.mem_singleton.1 hg]; rfl) lay ρ L gFn (List.mem_singleton_self _)) _ _
    (Func.enter_ok (f := gFn) rfl rfl (HVector.toDVals_types _))]
  refine (SetM.run_map _ _ _).2 (.inr (.inr ⟨r, ?_, rfl⟩))
  refine (Func.memStepPath_iff (Ev.notStuck_ub r)).2
    (.denote rfl rfl rfl rfl (memDenote_of lay ρ L rfl) rfl ?_)
  exact (Func.memStepPath_iff (Ev.notStuck_ub r)).2 (.denoteUB rfl rfl rfl rfl (memDenote_ub lay ρ
      L hr))

/-- `@count` is valid in its module. -/
theorem countFn_valid : countFn.Valid ubModule.context where
  bodyKind := rfl
  entry := ⟨_, rfl, rfl⟩
  reachable b hb := by
    have hentry : countFn.Reachable "entry" := .entry rfl
    simp only [countFn, Func.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hentry
    all_goals exact .step hentry ⟨_, List.mem_cons_self, rfl, by decide⟩
  labelsUnique := by decide
  namesUnique := by decide +kernel
  names x hx := Text.isName_iff.2 (by revert x; decide +kernel)
  labels b hb := Text.isName_iff.2 (by revert b; decide +kernel)
  types t ht := by revert t; decide +kernel
  blocksNonEmpty b hb := by
    simp only [countFn, Func.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> simp [op]
  ops := opValid_of (dom := []) (fun _ h => nomatch h) (by decide +kernel)
  inner := Func.inner_of_noRegions (by decide +kernel)
  dialect := by decide +kernel
  signature := (Func.sigProblems_eq_nil _ _).1 rfl

/-- `@g` is valid in its module. -/
theorem gFn_valid : gFn.Valid ubModule.context where
  bodyKind := rfl
  entry := ⟨_, rfl, rfl⟩
  reachable b hb := by
    simp only [gFn, Func.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact .entry rfl
  labelsUnique := by decide
  namesUnique := by decide +kernel
  names x hx := Text.isName_iff.2 (by revert x; decide +kernel)
  labels b hb := Text.isName_iff.2 (by revert b; decide +kernel)
  types t ht := by revert t; decide +kernel
  blocksNonEmpty b hb := by
    simp only [gFn, Func.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    simp [op]
  ops := opValid_of (dom := []) (fun _ h => nomatch h) (by decide +kernel)
  inner := Func.inner_of_noRegions (by decide +kernel)
  dialect := by decide +kernel
  signature := (Func.sigProblems_eq_nil _ _).1 rfl

/-- The module of `@count` and `@g` is valid. -/
theorem ubModule_valid : ubModule.Valid := Module.valid_of_flat
  (by decide)
  (by decide)
  (⟨by decide, by unfold LocTable.InLimits; decide +kernel, fun e he => by
    simp only [ubModule, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    simp [Location.WellFormed, Location.refs]⟩)
  (fun f hf => by
    simp only [ubModule, Module.funcs, List.filterMap_cons, Item.func?, List.filterMap_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact countFn_valid
    · exact gFn_valid)
  (by simp [ubModule])
  (by simp [ubModule])

/-- The new body of `@g`: it calls `@count` back on its argument. -/
def gBody : Region CoreDialect := ⟨none, [
    ⟨"entry", [], [
      op [("r", i 32)] (.call "count" [i 32] [i 32] []) ["x"] 0,
      op [] (.ret [i 32]) ["r"] 0]⟩]⟩

/-- The module with `@g`'s new body. -/
def ubModule' : Module CoreDialect := ubModule.replaceBody gFn.name gBody

/-- Its functions: `@count`, and `@g` with its new body. -/
theorem ubModule'_funcs : ubModule'.funcs = [countFn, { gFn with body := gBody }] := by
  rw [ubModule', Module.funcs_replaceBody]
  simp [ubModule, Module.funcs, Func.replaceBody, countFn, gFn]

/-- `@g` with its new body is valid in the module's context. -/
theorem gFn'_valid : ({ gFn with body := gBody } : Func CoreDialect).Valid ubModule.context where
  bodyKind := rfl
  entry := ⟨_, rfl, rfl⟩
  reachable b hb := by
    simp only [gBody, Func.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact .entry rfl
  labelsUnique := by decide
  namesUnique := by decide +kernel
  names x hx := Text.isName_iff.2 (by revert x; decide +kernel)
  labels b hb := Text.isName_iff.2 (by revert b; decide +kernel)
  types t ht := by revert t; decide +kernel
  blocksNonEmpty b hb := by
    simp only [gBody, Func.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    simp [op]
  ops := opValid_of (dom := []) (fun _ h => nomatch h) (by decide +kernel)
  inner := Func.inner_of_noRegions (by decide +kernel)
  dialect := by decide +kernel
  signature := (Func.sigProblems_eq_nil _ _).1 rfl

/-- The module with `@g`'s new body is valid too. -/
theorem ubModule'_valid : ubModule'.Valid :=
  Module.valid_replaceBody ubModule_valid
    (fun g hg hs => by
      simp only [ubModule, Module.funcs, List.filterMap_cons, Item.func?, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact absurd hs (by decide)
      · exact gFn'_valid)
    (fun g hg hs => by
      simp only [ubModule, Module.funcs, List.filterMap_cons, Item.func?, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact absurd hs (by decide)
      · decide +kernel)
    (fun g hg hs => by
      simp only [ubModule, Module.funcs, List.filterMap_cons, Item.func?, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact absurd hs (by decide)
      · decide +kernel)
    (fun g hg hs => by
      simp only [ubModule, Module.funcs, List.filterMap_cons, Item.func?, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact absurd hs (by decide)
      · decide +kernel)
    (fun g hg hs => by
      simp only [ubModule, Module.funcs, List.filterMap_cons, Item.func?, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact absurd hs (by decide)
      · decide +kernel)

-- The validation check accepts both modules. `@count` hits UB, in `@g`,
-- and with `@g`'s new body it calls itself back without end.
#guard ubModule.problems.isEmpty && ubModule'.problems.isEmpty
#guard runValid ubModule.print "@count" ["3"] == ubFor "udiv by zero"
#guard runValid ubModule'.print "@count" ["3"] (fuel := 1000) == exhausted

/-- `@g` with its new body refines `@g` with memory: `@g` hits UB on every
argument. -/
theorem g_isRefinedBy :
    gFn.memRuns lay ρ L ubModule ⊑ (gFn.replaceBody gFn.name gBody).memRuns lay ρ L ubModule' :=
  fun a =>
    let ⟨_, h⟩ := g_ub lay ρ L a
    Behaviour.ub_isRefinedBy ⟨2, h⟩ _

/-- So `@count`, which calls `@g` and itself, is refined with memory by
itself in the module with `@g`'s new body, which calls `@count` back. -/
theorem count_isRefinedBy : countFn.memRuns lay ρ L ubModule ⊑ countFn.memRuns lay ρ L ubModule' :=
  Core.caller_isRefinedBy lay ρ L ubModule_valid (g := gFn) (by simp [ubModule, Module.funcs])
    gBody (scalarReplacement (by decide +kernel) (by decide +kernel)
      (by simp [ubModule, Module.funcs]) (by simp [ubModule, Module.funcs])) (by decide +kernel)
    (reachesNoMemory_of_all _ (by decide +kernel)) (reachesNoMemory_of_all _ (by decide +kernel))
    (g_isRefinedBy lay ρ L) (by simp [ubModule, Module.funcs]) (by decide)

/-- Every function of the module is refined with memory by its counterpart
with `@g`'s new body. -/
theorem ubModule_isRefinedBy {f : Func CoreDialect} (hf : f ∈ ubModule.funcs) :
    f.memRuns lay ρ L ubModule ⊑ (f.replaceBody gFn.name gBody).memRuns lay ρ L ubModule' :=
  Core.replaceBody_isRefinedBy lay ρ L ubModule_valid (g := gFn) (by simp [ubModule, Module.funcs])
    gBody (scalarReplacement (by decide +kernel) (by decide +kernel) hf (by simp [ubModule, Module.funcs]))
    (by decide +kernel) (reachesNoMemory_of_all _ (by decide +kernel))
    (reachesNoMemory_of_all _ (by decide +kernel))
    (g_isRefinedBy lay ρ L) hf

end KoanTest
