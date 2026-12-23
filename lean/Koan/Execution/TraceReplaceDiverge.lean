import Koan.Execution.TraceCalleeDiverge
import Koan.Execution.TraceReplace
import Koan.Execution.TraceDiverge

/-!
# Congruence in the callee over traced runs, divergence included

Replace a callee's body under the hypothesis that its new traced behaviour
refines its old behaviour on each identical input. At the changed function
this hypothesis applies directly. At another function, the entry guard
selects source steps and supplies the old callee's entry guard on the
selected call. The general theorem for refined calls then covers returns,
UB, silent divergence and infinite event traces.

The pointwise theorem starts from any guarded input. Its whole-function
forms ask for the guard at each input, or just at each argument vector in
the initial state when applying the observation made at the end of a run.
-/

namespace Koan

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectTrace d] {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem d → N) (L : RunItems) [TyRefinement d.Ty] {M M' : Module d}
  {f : Func d}

variable (μ : Nat → N) (ar : AddrRule)

omit [TyRefinement d.Ty] in
/-- The traced runs of a function diverge silently after a trace exactly when
its traced runs from the memories the run starts with do: the same paths run
out of fuel. -/
theorem Func.traceRuns_diverge_iff_from {a : HVector toType (f.params.map (·.2))}
    {tr : List (DialectTrace.Acts d)} :
    traceObservable (f.traceRuns lay ρ L μ ar M a) (.diverge tr) ↔
      traceObservable (f.traceRunsFrom lay ρ L M (a, TraceState.init (RunItems.start d lay ρ L)))
        (.diverge tr) :=
  exists_congr fun _ => forall_congr' fun _ => exists_congr fun _ =>
    and_congr_left' (Func.traceRuns_exhausted_iff_from lay ρ L μ ar)

omit [TyRefinement d.Ty] in
/-- The traced runs of a function show an infinite trace exactly when its
traced runs from the memories the run starts with do: the same paths run out
of fuel. -/
theorem Func.traceRuns_reacts_iff_from {a : HVector toType (f.params.map (·.2))}
    {T : Nat → DialectTrace.Acts d} :
    traceObservable (f.traceRuns lay ρ L μ ar M a) (.reacts T) ↔
      traceObservable (f.traceRunsFrom lay ρ L M (a, TraceState.init (RunItems.start d lay ρ L)))
        (.reacts T) :=
  exists_congr fun _ => forall_congr' fun _ => exists_congr fun _ =>
    and_congr_left' (Func.traceRuns_exhausted_iff_from lay ρ L μ ar)

variable [TyPointers d.Ty]

/-- When a function's traced runs from the memories a run starts with and
nothing escaped refine another's, the traced state each return ends in included, its traced
runs refine the other's, each return seen at its end, when refinement of
values is transitive. -/
theorem Func.traceRuns_isRefinedBy_of_traceRunsFrom
    (htrans : ∀ {t : d.Ty} {u v w : ⟦t⟧}, TyRefinement.IsRefinedBy u v →
      TyRefinement.IsRefinedBy v w → TyRefinement.IsRefinedBy u w)
    {f' : Func d} {a : HVector toType (f.params.map (·.2))}
    {a' : HVector toType (f'.params.map (·.2))}
    (h : traceObservable (f.traceRunsFrom lay ρ L M (a, TraceState.init (RunItems.start d lay ρ L))) ⊑
      traceObservable
        (f'.traceRunsFrom lay ρ L M' (a', TraceState.init (RunItems.start d lay ρ L)))) :
    traceObservable (f.traceRuns lay ρ L μ ar M a) ⊑
      traceObservable (f'.traceRuns lay ρ L μ ar M' a') := by
  intro t' ht'
  cases t' with
  | ret tr o' =>
    obtain ⟨n, mt', hx, rfl⟩ := ht'
    obtain ⟨vs', s₁', hx', rfl⟩ := (Func.traceRuns_ret_iff_from lay ρ L μ ar).1 hx
    obtain ⟨t, ht, hle⟩ := h (.ret (Step.actsOf mt') (vs', s₁')) ⟨n, mt', hx', rfl⟩
    match t, ht, hle with
    | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
      exact ⟨.ub tr r, ⟨N, mt, (Func.traceRuns_ub_iff_from lay ρ L μ ar).2 hN, htr⟩, hle⟩
    | .ret tr ⟨vs, s₁⟩, ⟨N, mt, hN, htr⟩, ⟨hmt, hvs, hs₁⟩ =>
      refine ⟨.ret tr ⟨vs, s₁.mem, s₁.escaped, L.globalRoots d ρ⟩,
        ⟨N, mt, (Func.traceRuns_ret_iff_from lay ρ L μ ar).2 ⟨vs, s₁, hN, rfl⟩, htr⟩, hmt, ?_⟩
      rw [hs₁.2]
      exact End.isRefinedBy_of_mem (List.isRefinedBy_trans (DVal.isRefinedBy_trans htrans)) _ hvs
        hs₁.1
    | .diverge _, _, hle | .reacts _, _, hle => exact (hle : False).elim
  | ub tr r' =>
    obtain ⟨n, mt', hx, rfl⟩ := ht'
    obtain ⟨t, ht, hle⟩ := h (.ub (Step.actsOf mt') r')
      ⟨n, mt', (Func.traceRuns_ub_iff_from lay ρ L μ ar).1 hx, rfl⟩
    match t, ht, hle with
    | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
      exact ⟨.ub tr r, ⟨N, mt, (Func.traceRuns_ub_iff_from lay ρ L μ ar).2 hN, htr⟩, hle⟩
    | .ret _ _, _, hle | .diverge _, _, hle | .reacts _, _, hle => exact (hle : False).elim
  | diverge tr' =>
    obtain ⟨t, ht, hle⟩ := h _ ((Func.traceRuns_diverge_iff_from lay ρ L μ ar).1 ht')
    match t, ht, hle with
    | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
      exact ⟨.ub tr r, ⟨N, mt, (Func.traceRuns_ub_iff_from lay ρ L μ ar).2 hN, htr⟩, hle⟩
    | .diverge tr, ht, hle => exact ⟨_, (Func.traceRuns_diverge_iff_from lay ρ L μ ar).2 ht, hle⟩
    | .ret _ _, _, hle | .reacts _, _, hle => exact (hle : False).elim
  | reacts T' =>
    obtain ⟨t, ht, hle⟩ := h _ ((Func.traceRuns_reacts_iff_from lay ρ L μ ar).1 ht')
    match t, ht, hle with
    | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
      exact ⟨.ub tr r, ⟨N, mt, (Func.traceRuns_ub_iff_from lay ρ L μ ar).2 hN, htr⟩, hle⟩
    | .reacts T, ht, hle => exact ⟨_, (Func.traceRuns_reacts_iff_from lay ρ L μ ar).2 ht, hle⟩
    | .ret _ _, _, hle | .diverge _, _, hle => exact (hle : False).elim

/-! # Replacing a callee's body -/

variable {agree : TraceAgree d (TraceState N (unitsOf lay))}

omit [TyPointers d.Ty] in
/-- At one input, replacing a callee that refines the old body on identical
arguments and state preserves refinement in a caller whose entry is guarded.
At the changed function the replacement hypothesis applies directly. -/
theorem Func.traceRunsFrom_replaceBody_isRefinedBy_at (hooks : TraceHooksLaws d)
    (hfin : letI := DialectTrace.traceAt (d := d) lay ρ L
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay)))
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (hrefl : ∀ {t : d.Ty} (v : ⟦t⟧), TyRefinement.IsRefinedBy v v)
    (htrans : ∀ {t : d.Ty} {u v w : ⟦t⟧}, TyRefinement.IsRefinedBy u v →
      TyRefinement.IsRefinedBy v w → TyRefinement.IsRefinedBy u w)
    (htransE : ∀ {e₁ e₂ e₃ : DialectTrace.Event d}, e₁ ⊑ e₂ → e₂ ⊑ e₃ → e₁ ⊑ e₃)
    (hnd : (M.funcs.map (·.name)).Nodup) {g : Func d} (hg : g ∈ M.funcs) (b : Region d)
    (h293 : TraceHooksDefaultOn M.funcs ∨ ∀ x, M.func? x = (M.replaceBody g.name b).func? x)
    (h : g.traceRunsFrom lay ρ L M ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L (M.replaceBody g.name b))
    (hf : f ∈ M.funcs) (p : HVector toType (f.params.map (·.2)) × TraceState N (unitsOf lay))
    (entry : letI := DialectTrace.stepAt (d := d) lay ρ L
      f.name ≠ g.name →
        f.GuardedEntry (DialectTrace.Acts d) agree M (M.replaceBody g.name b)
        p.1.toDVals p.2 p.1.toDVals p.2 (fun callee a s a' s' =>
          callee.GuardedEntry (DialectTrace.Acts d) agree M M a s a' s')) :
    traceObservable (f.traceRunsFrom lay ρ L M p) ⊑
      traceObservable ((f.replaceBody g.name b).traceRunsFrom lay ρ L (M.replaceBody g.name b) p) := by
  letI := DialectTrace.stepAt (d := d) lay ρ L
  by_cases hfg : f.name = g.name
  · have heq : f = g := eq_of_nodup_map hnd hf hg hfg
    subst f
    exact h p
  change _ ⊑ traceObservable (Func.traceRunsFrom lay ρ L _
    { f with body := if f.name = g.name then b else f.body } p)
  rw [ite_eq_right hfg]
  exact Func.traceRunsFrom_isRefinedBy_of_calls lay ρ L hooks
    (h293.imp_left fun h => TraceHooksDefaultOn.replaceBody
      (TraceHooksDefaultOn.mono (fs' := f :: M.funcs) h fun g' hg' =>
        (List.mem_cons.1 hg').elim (· ▸ hf) id) g.name b)
    hfin hmono
    (Module.replaceBody_traceCallsRefined lay ρ L hooks hfin hmono htrans htransE hnd hg b h
      (fun callee a s a' s' => callee.GuardedEntry (DialectTrace.Acts d) agree M M a s a' s')
      (fun _ _ _ _ hentry => hentry)) (hmono f hf)
    (HVector.forall₂_refl (fun v => hrefl v) p.1) (TraceState.isRefinedBy_refl p.2) (entry hfg)

omit [TyPointers d.Ty] in
/-- Congruence at every input follows from an entry guard at each input. -/
theorem Func.traceRunsFrom_replaceBody_isRefinedBy (hooks : TraceHooksLaws d)
    (hfin : letI := DialectTrace.traceAt (d := d) lay ρ L
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay)))
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (hrefl : ∀ {t : d.Ty} (v : ⟦t⟧), TyRefinement.IsRefinedBy v v)
    (htrans : ∀ {t : d.Ty} {u v w : ⟦t⟧}, TyRefinement.IsRefinedBy u v →
      TyRefinement.IsRefinedBy v w → TyRefinement.IsRefinedBy u w)
    (htransE : ∀ {e₁ e₂ e₃ : DialectTrace.Event d}, e₁ ⊑ e₂ → e₂ ⊑ e₃ → e₁ ⊑ e₃)
    (hnd : (M.funcs.map (·.name)).Nodup) {g : Func d} (hg : g ∈ M.funcs) (b : Region d)
    (h293 : TraceHooksDefaultOn M.funcs ∨ ∀ x, M.func? x = (M.replaceBody g.name b).func? x)
    (h : g.traceRunsFrom lay ρ L M ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L (M.replaceBody g.name b))
    (hf : f ∈ M.funcs)
    (entries : letI := DialectTrace.stepAt (d := d) lay ρ L
      ∀ p : HVector toType (f.params.map (·.2)) × TraceState N (unitsOf lay), f.name ≠ g.name → f.GuardedEntry (DialectTrace.Acts d) agree M (M.replaceBody g.name b)
        p.1.toDVals p.2 p.1.toDVals p.2 (fun callee a s a' s' =>
          callee.GuardedEntry (DialectTrace.Acts d) agree M M a s a' s') := by
        intros
        solve_by_elim -synthAssignedInstances only [@Func.GuardedEntry.replacementAlways]) :
    f.traceRunsFrom lay ρ L M ⊑
      (f.replaceBody g.name b).traceRunsFrom lay ρ L (M.replaceBody g.name b) := fun p =>
  Func.traceRunsFrom_replaceBody_isRefinedBy_at lay ρ L hooks hfin hmono hrefl htrans htransE hnd hg b h293 h hf p (entries p)

/-- Congruence in the callee over traced runs, for a dialect whose ops show
events: in a module whose symbols are unique, replacing the body of its
function `@g` with one under which `@g`, run in the new module from given
traced states, refines `@g` in the old, refines every function of the module
over its traced runs, the end of each return included, divergence, silent and
with acts forever, included. It asks what congruence in the callee from given
traced states asks. -/
theorem Func.traceRuns_replaceBody_isRefinedBy (hooks : TraceHooksLaws d)
    (hfin : letI := DialectTrace.traceAt (d := d) lay ρ L
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay)))
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (hrefl : ∀ {t : d.Ty} (v : ⟦t⟧), TyRefinement.IsRefinedBy v v)
    (htrans : ∀ {t : d.Ty} {u v w : ⟦t⟧}, TyRefinement.IsRefinedBy u v →
      TyRefinement.IsRefinedBy v w → TyRefinement.IsRefinedBy u w)
    (htransE : ∀ {e₁ e₂ e₃ : DialectTrace.Event d}, e₁ ⊑ e₂ → e₂ ⊑ e₃ → e₁ ⊑ e₃)
    (hnd : (M.funcs.map (·.name)).Nodup) {g : Func d} (hg : g ∈ M.funcs) (b : Region d)
    (h293 : TraceHooksDefaultOn M.funcs ∨ ∀ x, M.func? x = (M.replaceBody g.name b).func? x)
    (h : g.traceRunsFrom lay ρ L M ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L (M.replaceBody g.name b))
    (hf : f ∈ M.funcs)
    (entries : letI := DialectTrace.stepAt (d := d) lay ρ L
      ∀ a : HVector toType (f.params.map (·.2)), f.name ≠ g.name →
        let s := TraceState.init (RunItems.start d lay ρ L)
        f.GuardedEntry (DialectTrace.Acts d) agree M (M.replaceBody g.name b) a.toDVals s a.toDVals s
          (fun callee v t v' t' => callee.GuardedEntry (DialectTrace.Acts d) agree M M v t v' t') := by
          intros
          solve_by_elim -synthAssignedInstances only [@Func.GuardedEntry.replacementAlways]) :
    f.traceRuns lay ρ L μ ar M ⊑
      (f.replaceBody g.name b).traceRuns lay ρ L μ ar (M.replaceBody g.name b) := fun a =>
  Func.traceRuns_isRefinedBy_of_traceRunsFrom lay ρ L μ ar htrans
    (Func.traceRunsFrom_replaceBody_isRefinedBy_at lay ρ L hooks hfin hmono hrefl htrans htransE hnd hg b h293 h hf
      (a, TraceState.init (RunItems.start d lay ρ L)) (entries a))

end Koan
