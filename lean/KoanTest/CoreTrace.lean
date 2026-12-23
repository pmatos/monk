import KoanTest.RefineCallsFrom

/-!
Checks of the installed core external-call semantics and guarded refinement
on recursive functions and on replacement of a callee in a caller.
-/

namespace KoanTest

open Koan Core Example

/-- The arithmetic examples have no volatile access (`noDecl` rules out
external declarations). This remains true at each suffix, jump, recursive
entry and tail entry. -/
private def quietFunction (f : Func CoreDialect) : Bool :=
  f.blocks.all (fun b => b.body.all (fun o => !o.op.isVolatile))

private theorem quietBlock {f : Func CoreDialect} (hf : quietFunction f = true)
    {b : Block CoreDialect} (hb : b ∈ f.blocks) {o : Operation CoreDialect} (ho : o ∈ b.body) :
    o.op.isVolatile = false := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hf b hb) o ho
  simpa using h

private theorem quietEntry {f : Func CoreDialect} (hf : quietFunction f = true) {vs body env}
    (h : f.enter vs = .ok (body, env)) : ∀ o ∈ body, o.op.isVolatile = false := by
  obtain ⟨e, he, _, _, h⟩ := Func.enter_eq_ok h
  cases h
  exact fun _ ho => quietBlock hf (List.mem_of_mem_head? he) ho

private theorem guardNoDecl {N : Type} [DecidableEq N] {lay : N → MemLayout} {names : Nat → N}
    [DialectDenote CoreDialect (TraceM (Step (DialectTrace.Acts CoreDialect)) (TraceState N (unitsOf lay)))]
    [DialectExtCall CoreDialect (TraceM (Step (DialectTrace.Acts CoreDialect)) (TraceState N (unitsOf lay)))]
    {M M' : Module CoreDialect} (noDecl : ∀ sym ts rs, M'.declares sym ts rs = false)
    (quiet : M.funcs.all quietFunction = true) (f : Func CoreDialect) (hf : quietFunction f = true)
    {v v' : List (DVal CoreDialect)} {s s' : TraceState N (unitsOf lay)}
    {atCall : Func CoreDialect → CallInputRel CoreDialect (TraceState N (unitsOf lay))}
    (all : ∀ g, g ∈ M.funcs → ∀ a u a' u', atCall g a u a' u') :
    f.GuardedEntry (DialectTrace.Acts CoreDialect) (Core.traceAgree lay names) M M'
      v s v' s' atCall := by
  refine ⟨fun c _ => quietFunction c.f = true ∧ ∀ o ∈ c.os, o.op.isVolatile = false, ?_,
    fun _ _ _ _ _ _ _ _ h _ _ _ _ => ⟨hf, quietEntry hf h⟩⟩
  constructor
  · intro c c' o os xs ys good hos _ _ _ _ _ _
    have hc := good.2 o (hos ▸ List.mem_cons_self)
    change o.op.volatileAgree names _ _ _ _
    rw [Op.volatileAgree_of_ordinary _ _ hc]
    trivial
  · intro c _ _ _ _ good _ ex
    obtain ⟨z, t, F, hz, hm, ht⟩ := ex
    refine ⟨_, _, _, hz, hm, ht, ?_⟩
    cases hz with
    | goto _ _ _ _ _ hj =>
      obtain ⟨_, _, _, hb, _⟩ := Func.jump_eq_ok hj
      exact ⟨good.1, fun _ ho => quietBlock good.1 (Func.block?_some hb).1 ho⟩
    | _ => exact ⟨good.1, fun o ho => good.2 o (.tail _ ho)⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf _ hen ex
    obtain ⟨a, t, u, hc, hr, ht, hs⟩ := ex
    have hm := List.mem_of_find?_eq_some hf
    have hq := List.all_eq_true.mp quiet _ hm
    exact ⟨a, t, u, hc, hr, ht, hs,
      fun eq _ _ _ _ _ _ _ _ _ _ => ⟨eq ▸ hq, quietEntry (eq ▸ hq) hen⟩, fun _ => all _ hm _ _ _ _⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf _ hen ex
    obtain ⟨a, t, u, hc, hr, ht, hs⟩ := ex
    have hm := List.mem_of_find?_eq_some hf
    have hq := List.all_eq_true.mp quiet _ hm
    exact ⟨a, t, u, hc, hr, ht, hs,
      fun eq _ _ _ _ _ _ _ _ _ _ => ⟨eq ▸ hq, quietEntry (eq ▸ hq) hen⟩, fun _ => all _ hm _ _ _ _⟩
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
  exact Func.traceObservable_of_internalMemEnd _ _ _ (Core.opFollowsMem _ _ _)
    (HooksFollowMem.ofLift Core.traceHooksLift _ _ _) _ _ _ _ _
    (by intro h; cases h) (by intro _ _ h; cases h) h

/-- An ordinary GPU UB is covered at its own budget, even in a module that
also declares external functions, from an entry that reaches no assembly. No
module validity assumption is needed. -/
example [Gpu.WorkItem] (M : Module CoreGpu) (f : Func CoreGpu)
    (quiet : M.table.reachesOp Gpu.opAssembly f = false)
    (a : HVector toType (f.params.map (·.2))) {n r} (hr : ¬ IsWorldStandIn r)
    (h : Run.outcomes (f.memEndRuns M.layout.entry Gpu.memName M.runItems id AddrRule.ignore M a n) (.ub r)) :
    traceObservable (f.observedRuns M.layout.entry Gpu.memName M.runItems id M a) (.ub [] r) :=
  Gpu.observedRuns_of_memEnd M f quiet a (o := .ub r) (by intro h; cases h)
    (by intro _ stand eq; cases eq; exact hr stand) h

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
    (guardNoDecl (fun _ _ _ => rfl) (by decide) _ (by decide) (fun _ _ _ _ _ _ => trivial))

/-- And at every world: each outcome of `@fact` on `5` at a world is allowed
by an outcome of `@fact` on a poison argument. -/
theorem fact_traceArgs_world :
    ∀ w t, (traceObservable (factFn.observedRuns recModule.layout.entry id recModule.runItems id
        recModule (.cons (.value 5) .nil))).atWorld w t →
      ∃ s, traceObservable (factFn.observedRuns recModule.layout.entry id recModule.runItems id
        recModule (.cons .poison .nil)) s ∧ s ⊑ t :=
  letI := DialectTrace.stepAt (d := CoreDialect) recModule.layout.entry id recModule.runItems
  Core.trace_args_isRefinedBy_world _ _ _ _ recModule factFn ⟨trivial, trivial⟩
    (guardNoDecl (fun _ _ _ => rfl) (by decide) _ (by decide) (fun _ _ _ _ _ _ => trivial))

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
    (by simp [ubModule, Module.funcs]) noBlocks (by decide +kernel) (noBlocks_trace L)
    (by simp [ubModule, Module.funcs])
    (fun _ _ => guardNoDecl (fun _ _ _ => rfl) (by decide) _ (by decide)
      (fun g hg _ _ _ _ => guardNoDecl (fun _ _ _ => rfl) (by decide) g
        (List.all_eq_true.mp (show ubModule.funcs.all quietFunction = true by decide) g hg)
        (fun _ _ _ _ _ _ => trivial)))

/-- And at every world. -/
theorem count_traceIsRefinedBy_world (L : RunItems) :
    ∀ a w t, (traceObservable ((countFn.replaceBody gFn.name noBlocks).observedRuns
        ubModule.layout.entry id L id (ubModule.replaceBody gFn.name noBlocks) a)).atWorld w t →
      ∃ s, traceObservable (countFn.observedRuns ubModule.layout.entry id L id ubModule a) s ∧
        s ⊑ t :=
  letI := DialectTrace.stepAt (d := CoreDialect) ubModule.layout.entry id L
  Core.trace_replaceBody_isRefinedBy_of_from_world _ _ L _ ubModule_valid
    (by simp [ubModule, Module.funcs]) noBlocks (by decide +kernel) (noBlocks_trace L)
    (by simp [ubModule, Module.funcs])
    (fun _ _ => guardNoDecl (fun _ _ _ => rfl) (by decide) _ (by decide)
      (fun g hg _ _ _ _ => guardNoDecl (fun _ _ _ => rfl) (by decide) g
        (List.all_eq_true.mp (show ubModule.funcs.all quietFunction = true by decide) g hg)
        (fun _ _ _ _ _ _ => trivial)))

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
