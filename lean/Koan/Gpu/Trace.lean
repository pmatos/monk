import Koan.Gpu.TraceExtCall

/-!
# Guarded refinement over CoreGpu traces

At each work-item, ordinary GPU and core operations lift their memory rules.
Declaration calls use the core rule and compare ordered lists of escaped
allocations. The guard follows a matching source path through direct calls,
recursion, and replacement in a nested table. As in the core's traces,
the core's memory rules here are its ordinary projection, in which inline
assembly has no computation.
-/

namespace Koan.Gpu

/-- Fixed-alphabet traces use the ordinary projection of the core, as the
core's own traces do. -/
local instance : DialectMemDenote CoreDialect := Core.ordinaryMemory

variable [WorkItem]

/-- The world's default answer to an event of the sum: the core's. -/
instance coreGpu_instInhabitedAnswer : Inhabited (DialectTrace.Answer CoreGpu) := ⟨.inl default⟩

/-- Refinement of the sum's events is reflexive. -/
theorem event_isRefinedBy_refl : ∀ ev : DialectTrace.Event CoreGpu, ev ⊑ ev :=
  Dialect.sum.event_isRefinedBy_refl Core.Event.isRefinedBy_refl fun e => (e : Empty).elim

/-- Refinement of the sum's events is transitive. -/
theorem event_isRefinedBy_trans {e₁ e₂ e₃ : DialectTrace.Event CoreGpu} :
    e₁ ⊑ e₂ → e₂ ⊑ e₃ → e₁ ⊑ e₃ :=
  Dialect.sum.event_isRefinedBy_trans Core.Event.isRefinedBy_trans fun {e₁} => (e₁ : Empty).elim

variable {M : Module CoreGpu} {t : SymbolTable CoreGpu} {f : Func CoreGpu} {N : Type}
  [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem CoreGpu → N) (L : RunItems)
  (μ : Nat → N)

/-- Each op of the sum runs, in its traced semantics, by its rule with memory,
lifted onto the memories of the traced state, wherever a run names the
sum's memories: each core op does in the core, and each op of `gpu` in
`gpu`. -/
theorem opLiftsMem : ∀ op, OpLiftsMem (d := CoreGpu) lay ρ L op :=
  Dialect.sum.opLiftsMem lay ρ L (fun o => Core.opLiftsMem lay _ L o)
    (OpLiftsMem.ofMem (d := GpuDialect) lay ρ L)

/-- Ordinary ops inherit monotonicity from memory. At a declaration the
guard supplies equal escaped lists for the call being compared. -/
theorem traceOpsMonotone (g : Func CoreGpu) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    g.TraceOpsMonotone (DialectTrace.Acts CoreGpu) (TraceState N (unitsOf lay))
      (TraceAgree.calls (ExtAgree.escaped (d := CoreGpu) (fun n => ρ (.inl n)))) :=
  Func.TraceOpsMonotone.ofOpLift lay ρ L (opLiftsMem lay ρ L)
    (extCall_monotone lay ρ L) (ordinary_memOpsMonotone lay ρ L g)

/-- At fixed world answers every op, including a declaration call, has
finitely many outcomes. -/
theorem opsTraceFinite :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    OpsTraceFinite CoreGpu (DialectTrace.Event CoreGpu) (DialectTrace.Answer CoreGpu)
      (TraceState N (unitsOf lay)) :=
  OpsTraceFinite.ofOpLift lay ρ L (opLiftsMem lay ρ L) (extCall_finite lay ρ L) (ordinary_opsFinite lay ρ L)

/-- Refined arguments give refining observable runs when the entry guard
can keep the two calls' escaped lists equal at each declaration. -/
theorem trace_args_isRefinedBy (M : Module CoreGpu) (f : Func CoreGpu)
    {a a' : HVector toType (f.params.map (·.2))} (h : a.Forall₂ TyRefinement.IsRefinedBy a')
    (entry : letI := DialectTrace.stepAt (d := CoreGpu) lay ρ L
      let s := TraceState.init (RunItems.start CoreGpu lay ρ L)
      f.GuardedEntry (DialectTrace.Acts CoreGpu) (TraceAgree.calls (ExtAgree.escaped (d := CoreGpu) (fun n => ρ (.inl n)))) M M
        a.toDVals s a'.toDVals s) :
    traceObservable (f.observedRuns lay ρ L μ M a) ⊑
      traceObservable (f.observedRuns lay ρ L μ M a') :=
  Func.traceRuns_isRefinedBy_of_traceRunsFrom lay ρ L μ _ isRefinedBy_trans
    (Func.traceRunsFrom_isRefinedBy_of_args lay ρ L (opsTraceFinite lay ρ L)
      (fun g _ => traceOpsMonotone lay ρ L g) (traceOpsMonotone lay ρ L f)
      h (TraceState.isRefinedBy_refl _) entry)

/-- The guarded refined-argument theorem at every world. -/
theorem trace_args_isRefinedBy_world (M : Module CoreGpu) (f : Func CoreGpu)
    {a a' : HVector toType (f.params.map (·.2))} (h : a.Forall₂ TyRefinement.IsRefinedBy a')
    (entry : letI := DialectTrace.stepAt (d := CoreGpu) lay ρ L
      let s := TraceState.init (RunItems.start CoreGpu lay ρ L)
      f.GuardedEntry (DialectTrace.Acts CoreGpu) (TraceAgree.calls (ExtAgree.escaped (d := CoreGpu) (fun n => ρ (.inl n)))) M M
        a.toDVals s a'.toDVals s) :
    ∀ w t, (traceObservable (f.observedRuns lay ρ L μ M a')).atWorld w t →
      ∃ s, traceObservable (f.observedRuns lay ρ L μ M a) s ∧ s ⊑ t :=
  TBehaviour.isRefinedBy_iff_world.1 (trace_args_isRefinedBy lay ρ L μ M f h entry)

/-- Replacing a callee preserves guarded callers when the new callee refines
the old at each identical argument vector and traced state. -/
theorem trace_replaceBody_isRefinedBy_of_from (hM : M.Valid) (ht : t ∈ M.tables)
    {g : Func CoreGpu} (hg : g ∈ t.funcs) (b : Region CoreGpu)
    (h : g.traceRunsFrom lay ρ L (M.nest t) ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L ((M.nest t).replaceBody g.name b))
    (hf : f ∈ t.funcs)
    (entries : letI := DialectTrace.stepAt (d := CoreGpu) lay ρ L
      ∀ a : HVector toType (f.params.map (·.2)), f.name ≠ g.name →
        let s := TraceState.init (RunItems.start CoreGpu lay ρ L)
        f.GuardedEntry (DialectTrace.Acts CoreGpu) (TraceAgree.calls (ExtAgree.escaped (d := CoreGpu) (fun n => ρ (.inl n)))) (M.nest t)
          ((M.nest t).replaceBody g.name b) a.toDVals s a.toDVals s
          (fun callee v u v' u' => callee.GuardedEntry (DialectTrace.Acts CoreGpu)
            (TraceAgree.calls (ExtAgree.escaped (d := CoreGpu) (fun n => ρ (.inl n)))) (M.nest t) (M.nest t) v u v' u')) :
    f.observedRuns lay ρ L μ (M.nest t) ⊑
      (f.replaceBody g.name b).observedRuns lay ρ L μ ((M.nest t).replaceBody g.name b) :=
  Func.traceRuns_replaceBody_isRefinedBy lay ρ L μ _ (opsTraceFinite lay ρ L)
    (fun g _ => traceOpsMonotone lay ρ L g) isRefinedBy_refl isRefinedBy_trans
    event_isRefinedBy_trans (hM.nest ht).symbolsUnique hg b h hf entries

/-- The guarded replacement theorem at every world. -/
theorem trace_replaceBody_isRefinedBy_of_from_world (hM : M.Valid) (ht : t ∈ M.tables)
    {g : Func CoreGpu} (hg : g ∈ t.funcs) (b : Region CoreGpu)
    (h : g.traceRunsFrom lay ρ L (M.nest t) ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L ((M.nest t).replaceBody g.name b))
    (hf : f ∈ t.funcs)
    (entries : letI := DialectTrace.stepAt (d := CoreGpu) lay ρ L
      ∀ a : HVector toType (f.params.map (·.2)), f.name ≠ g.name →
        let s := TraceState.init (RunItems.start CoreGpu lay ρ L)
        f.GuardedEntry (DialectTrace.Acts CoreGpu) (TraceAgree.calls (ExtAgree.escaped (d := CoreGpu) (fun n => ρ (.inl n)))) (M.nest t)
          ((M.nest t).replaceBody g.name b) a.toDVals s a.toDVals s
          (fun callee v u v' u' => callee.GuardedEntry (DialectTrace.Acts CoreGpu)
            (TraceAgree.calls (ExtAgree.escaped (d := CoreGpu) (fun n => ρ (.inl n)))) (M.nest t) (M.nest t) v u v' u')) :
    ∀ a w t', (traceObservable ((f.replaceBody g.name b).observedRuns lay ρ L μ
        ((M.nest t).replaceBody g.name b) a)).atWorld w t' →
      ∃ s, traceObservable (f.observedRuns lay ρ L μ (M.nest t) a) s ∧ s ⊑ t' :=
  FuncTraceRuns.isRefinedBy_iff_world.1
    (trace_replaceBody_isRefinedBy_of_from lay ρ L μ hM ht hg b h hf entries)

end Koan.Gpu
