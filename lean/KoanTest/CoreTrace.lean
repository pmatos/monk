import KoanTest.RefineCallsFrom

/-!
Checks of the installed core external-call semantics and guarded refinement
on recursive functions and on replacement of a callee in a caller.
-/

namespace KoanTest

open Koan Core Example

/-- A module with no declaration guards even unequal refined inputs.
At replaced callees, it supplies the old callee's own entry condition. -/
private theorem guardNoDecl {N : Type} {w : N → Nat} [DecidableEq N]
    [DialectDenote CoreDialect (TraceM (Step (DialectTrace.Acts CoreDialect)) (TraceState N w))]
    [DialectExtCall CoreDialect (TraceM (Step (DialectTrace.Acts CoreDialect)) (TraceState N w))]
    {M M' : Module CoreDialect} (noDecl : ∀ sym ts rs, M'.declares sym ts rs = false)
    (f : Func CoreDialect) {v v' : List (DVal CoreDialect)} {s s' : TraceState N w}
    {agree : CallInputRel CoreDialect (TraceState N w)}
    {atCall : Func CoreDialect → CallInputRel CoreDialect (TraceState N w)}
    (all : ∀ g a u a' u', atCall g a u a' u') :
    f.GuardedEntry (DialectTrace.Acts CoreDialect) agree M M'
      v s v' s' atCall := by
  refine ⟨fun _ _ => True, ?_, fun _ _ _ _ _ => trivial⟩
  constructor
  · intros; trivial
  · exact fun _ _ ⟨c, t, F, hn, hm, ht⟩ => ⟨c, t, F, hn, hm, ht, trivial⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ _ ⟨a, t, u, hc, hr, ht, hs⟩ =>
      ⟨a, t, u, hc, hr, ht, hs, fun _ _ _ => trivial, fun _ => all _ _ _ _ _⟩
  · exact fun _ _ _ _ _ _ _ _ _ declared _ => by
      rw [noDecl] at declared
      contradiction

/-- The factorial's memory returns still appear in its traced behaviour with
an empty trace and the same observed end. This uses the path it actually
took through its recursive calls. -/
example (a : HVector toType (factFn.params.map (·.2))) {n e}
    (h : Run.outcomes (factFn.memEndRuns recModule.layout.entry id recModule.runItems id
      AddrRule.ignore recModule a n) (.ret e)) :
    traceObservable (factFn.observedRuns recModule.layout.entry id recModule.runItems id recModule a)
      (.ret [] e) := by
  have quiet : reachesAssembly recModule.table factFn = false :=
    scalarEntry (by decide +kernel) (by simp [recModule, Module.funcs])
  have runs : (letI := Core.ordinaryMemory; factFn.memEndRuns recModule.layout.entry id recModule.runItems id
      AddrRule.ignore recModule a n) = factFn.memEndRuns recModule.layout.entry id recModule.runItems id
      AddrRule.ignore recModule a n := by
    unfold Func.memEndRuns
    rw [Core.ordinary_run_eq _ _ _ _ _ quiet a n]
  rw [← runs] at h
  letI := Core.ordinaryMemory
  exact Func.traceObservable_of_internalMemEnd _ _ _ (Core.opLiftsMem _ _ _) _ _ _ _ _
    (by intro h; cases h) (by intro h; cases h) h

/-- An ordinary GPU UB is covered at its own budget, even in a module that
also declares external functions, from an entry that reaches no assembly. No
module validity assumption is needed. -/
example [Gpu.WorkItem] (M : Module CoreGpu) (f : Func CoreGpu)
    (quiet : M.table.reachesOp Gpu.opAssembly f = false)
    (a : HVector toType (f.params.map (·.2))) {n r} (hr : r ≠ extCallUB)
    (h : Run.outcomes (f.memEndRuns M.layout.entry Gpu.memName M.runItems id AddrRule.ignore M a n) (.ub r)) :
    traceObservable (f.observedRuns M.layout.entry Gpu.memName M.runItems id M a) (.ub [] r) :=
  Gpu.observedRuns_of_memEnd M f quiet a (by intro h; cases h) (fun h => hr (Outcome.ub.inj h)) h

/-! # Refined arguments -/

/-- `@fact` on a poison argument is refined by `@fact` on `5`, over traced
runs. -/
theorem fact_traceArgs :
    traceObservable (factFn.observedRuns recModule.layout.entry id recModule.runItems id recModule
        (.cons .poison .nil)) ⊑
      traceObservable (factFn.observedRuns recModule.layout.entry id recModule.runItems id
        recModule (.cons (.value 5) .nil)) :=
  letI := DialectTrace.stepAt (d := CoreDialect) recModule.layout.entry id recModule.runItems
  Core.trace_args_isRefinedBy _ _ _ _ recModule factFn ⟨trivial, trivial⟩
    (guardNoDecl (fun _ _ _ => rfl) _ (fun _ _ _ _ _ => trivial))

/-- And at every world: each outcome of `@fact` on `5` at a world is allowed
by an outcome of `@fact` on a poison argument. -/
theorem fact_traceArgs_world :
    ∀ w t, (traceObservable (factFn.observedRuns recModule.layout.entry id recModule.runItems id
        recModule (.cons (.value 5) .nil))).atWorld w t →
      ∃ s, traceObservable (factFn.observedRuns recModule.layout.entry id recModule.runItems id
        recModule (.cons .poison .nil)) s ∧ s ⊑ t :=
  letI := DialectTrace.stepAt (d := CoreDialect) recModule.layout.entry id recModule.runItems
  Core.trace_args_isRefinedBy_world _ _ _ _ recModule factFn ⟨trivial, trivial⟩
    (guardNoDecl (fun _ _ _ => rfl) _ (fun _ _ _ _ _ => trivial))

/-! # Congruence in the callee -/

/-- The replaced body with no entry block contributes no observable path,
even from traced states that already hold escaped allocations. -/
private theorem noBlocks_trace (L : RunItems) :
    gFn.traceRunsFrom ubModule.layout.entry id L ubModule ⊑
      (gFn.replaceBody gFn.name noBlocks).traceRunsFrom ubModule.layout.entry id L
        (ubModule.replaceBody gFn.name noBlocks) := by
  letI := DialectTrace.stepAt (d := CoreDialect) ubModule.layout.entry id L
  intro ⟨a, s⟩ t ht
  cases t with
  | ret tr vs =>
    obtain ⟨_, _, h, -⟩ := ht
    obtain ⟨_, _, hen, -⟩ := Func.traceFrom_ret_iff.1 h
    cases hen
  | ub tr r =>
    obtain ⟨_, _, h, -⟩ := ht
    obtain ⟨_, _, hen, -⟩ := Func.traceFrom_ub_iff.1 h
    cases hen
  | diverge tr | reacts tr =>
    obtain ⟨_, h⟩ := ht
    obtain ⟨_, h, -⟩ := h 0
    obtain ⟨_, _, _, hen, -⟩ := Func.traceFrom_exhausted_iff.1 h
    cases hen

/-- `@count` is refined by itself over traced runs in the module where `@g`
has no blocks, with no budget. -/
theorem count_traceIsRefinedBy (L : RunItems) :
    countFn.observedRuns ubModule.layout.entry id L id ubModule ⊑
      (countFn.replaceBody gFn.name noBlocks).observedRuns ubModule.layout.entry id L id
        (ubModule.replaceBody gFn.name noBlocks) :=
  letI := DialectTrace.stepAt (d := CoreDialect) ubModule.layout.entry id L
  Core.trace_replaceBody_isRefinedBy_of_from _ _ L _ ubModule_valid
    (by simp [ubModule, Module.funcs]) noBlocks (noBlocks_trace L)
    (by simp [ubModule, Module.funcs])
    (fun _ _ => guardNoDecl (fun _ _ _ => rfl) _
      (fun _ _ _ _ _ => guardNoDecl (fun _ _ _ => rfl) _ (fun _ _ _ _ _ => trivial)))

/-- And at every world. -/
theorem count_traceIsRefinedBy_world (L : RunItems) :
    ∀ a w t, (traceObservable ((countFn.replaceBody gFn.name noBlocks).observedRuns
        ubModule.layout.entry id L id (ubModule.replaceBody gFn.name noBlocks) a)).atWorld w t →
      ∃ s, traceObservable (countFn.observedRuns ubModule.layout.entry id L id ubModule a) s ∧
        s ⊑ t :=
  letI := DialectTrace.stepAt (d := CoreDialect) ubModule.layout.entry id L
  Core.trace_replaceBody_isRefinedBy_of_from_world _ _ L _ ubModule_valid
    (by simp [ubModule, Module.funcs]) noBlocks (noBlocks_trace L)
    (by simp [ubModule, Module.funcs])
    (fun _ _ => guardNoDecl (fun _ _ _ => rfl) _
      (fun _ _ _ _ _ => guardNoDecl (fun _ _ _ => rfl) _ (fun _ _ _ _ _ => trivial)))

/-! # Axioms -/

/-- info: 'Koan.End.isRefinedBy_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.End.isRefinedBy_of_mem

/-- info: 'Koan.Func.traceRuns_isRefinedBy_of_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.traceRuns_isRefinedBy_of_from

/-- info: 'Koan.Core.trace_args_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.trace_args_isRefinedBy

/-- info: 'Koan.Core.trace_args_isRefinedBy_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.trace_args_isRefinedBy_world

/-- info: 'Koan.Func.traceRunsFrom_isRefinedBy_of_memRunsFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.traceRunsFrom_isRefinedBy_of_memRunsFrom

/-- info: 'Koan.Func.traceRunsFrom_noActs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.traceRunsFrom_noActs

/-- info: 'Koan.Core.trace_replaceBody_isRefinedBy_of_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.trace_replaceBody_isRefinedBy_of_from

/-- info: 'Koan.Core.trace_replaceBody_isRefinedBy_of_from_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Core.trace_replaceBody_isRefinedBy_of_from_world

/-- info: 'KoanTest.fact_traceArgs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.fact_traceArgs

/-- info: 'KoanTest.count_traceIsRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.count_traceIsRefinedBy

/-- info: 'KoanTest.fact_traceArgs_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.fact_traceArgs_world

/-- info: 'KoanTest.count_traceIsRefinedBy_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KoanTest.count_traceIsRefinedBy_world

/-- info: 'Koan.Func.traceRuns_args_isRefinedBy_of_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.traceRuns_args_isRefinedBy_of_lawful

/-- info: 'Koan.Func.traceRuns_replaceBody_isRefinedBy_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.traceRuns_replaceBody_isRefinedBy_of_bound

/-- info: 'Koan.Func.traceRuns_replaceBody_isRefinedBy_of_opsFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Func.traceRuns_replaceBody_isRefinedBy_of_opsFinite

/-- info: 'Koan.Gpu.trace_args_isRefinedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Gpu.trace_args_isRefinedBy

/-- info: 'Koan.Gpu.trace_args_isRefinedBy_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Gpu.trace_args_isRefinedBy_world

/-- info: 'Koan.Gpu.trace_replaceBody_isRefinedBy_of_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Gpu.trace_replaceBody_isRefinedBy_of_from

/-- info: 'Koan.Gpu.trace_replaceBody_isRefinedBy_of_from_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Koan.Gpu.trace_replaceBody_isRefinedBy_of_from_world

end KoanTest
