import Koan.Gpu.TraceExtCall
import Koan.Sum.TraceOperation
import Koan.Gpu.AsmQuietRuns

/-!
# Guarded refinement over CoreGpu traces

At each work-item, ordinary GPU and core operations lift their memory rules.
The sum injects each volatile request from the core. Declaration calls compare
ordered lists of escaped allocations, and volatile stores compare the grants
from their stored values. The guard follows a matching source path through direct calls,
recursion, and replacement in a nested table. As in the core's traces,
the core's memory rules here are its ordinary projection, in which inline
assembly has no computation.
A call runs the core's `byval` and `sret` copies by lifting their rules
with memory. Until a black box can speak of a tail call (#293), replacing a
callee asks that the module's functions hold no such marker.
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

/-- Only the core side has volatile accesses. -/
def opVolatile : CoreGpu.Op → Bool
  | .inl op => op.isVolatile
  | .inr _ => false

/-- A store compares grants from the stored value. A declaration compares
grants from all its arguments. -/
def traceAgree : TraceAgree CoreGpu (TraceState N (unitsOf lay)) where
  external := ExtAgree.escaped (fun n => ρ (.inl n))
  operation
    | .inl op => fun xs s ys t => op.volatileAgree (fun n => ρ (.inl n))
        (xs.map coreVal) s (ys.map coreVal) t
    | .inr _ => ExtAgree.always

omit [WorkItem] in
theorem coreVal_ofSum : ∀ {ts : List Core.Ty}
    (xs : HVector (toType (Ty := CoreGpu.Ty)) (ts.map .inl)),
    xs.toDVals.map coreVal = (HVector.ofSum (base := CoreDialect) (e := GpuExt) xs).toDVals
  | [], .nil => rfl
  | _ :: _, .cons _ xs => congrArg (_ :: ·) (coreVal_ofSum xs)

/-- Each ordinary operation of the sum runs by its lifted memory rule. -/
theorem opLiftsMem (op : CoreGpu.Op) (h : opVolatile op = false) : OpLiftsMem lay ρ L op := by
  cases op with
  | inl o => exact Dialect.sum.opLiftsMem_inl lay ρ L (Core.opLiftsMem lay _ L o h)
  | inr o => exact Dialect.sum.opLiftsMem_inr lay ρ L (OpLiftsMem.ofMem (d := GpuDialect) lay ρ L o)

/-- World interactions occur in the value-producing rule. Exit and callee
selection retain their memory rules for every operation. -/
theorem opExitPickLift (op : CoreGpu.Op) (args : HVector toType (sig op)) :
    letI := DialectMemDenote.denoteAt (d := CoreGpu) lay ρ L
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    TraceM.liftMem (Mem := N) (unit := unitsOf lay) (A := DialectTrace.Acts CoreGpu) (DialectDenote.exit op args) =
      DialectDenote.exit op args ∧ ∀ ok,
      TraceM.liftMem (Mem := N) (unit := unitsOf lay) (A := DialectTrace.Acts CoreGpu) (DialectDenote.pick op ok args) =
        DialectDenote.pick op ok args := by
  cases op with
  | inr _ => exact (opLiftsMem lay ρ L _ rfl args).2
  | inl o =>
    exact ⟨(TraceM.mapActs_liftMem _ _).symm, fun _ => (TraceM.mapActs_liftMem _ _).symm⟩

/-- The sum runs the core's `byval` and `sret` copies in the traced layer by
lifting their rules with memory, as `gpu` lifts its defaults. -/
theorem traceHooksLift : TraceHooksLift CoreGpu :=
  Dialect.sum.traceHooksLift (base := CoreDialect) (e := GpuExt) Core.traceHooksLift
    TraceHooksLift.of_liftsMem

/-- The sum's traced hooks meet the laws that the traced theorems ask: they
show nothing, have finitely many outcomes and are monotone. -/
theorem traceHooksLaws : TraceHooksLaws CoreGpu :=
  TraceHooksLaws.ofLift traceHooksLift ordinary_memHooksMonotone fun lay ρ L =>
    (ordinary_opsFinite lay ρ L).2.2

/-- The sum does the default in the traced layer at the places of functions
with no `byval` or `sret` marker. -/
theorem traceHooksDefaultOn {fs : List (Func CoreGpu)} (h : ∀ g ∈ fs, Core.copyFree g = true) :
    TraceHooksDefaultOn fs :=
  TraceHooksDefaultOn.ofLift traceHooksLift (ordinary_memHooksDefaultOn h)

/-- Every ordinary result or genuine fault of the world-free sum has its
silent path in the traced sum. -/
theorem opFollowsMem (op : CoreGpu.Op) : OpFollowsMem lay ρ L op := by
  cases op with
  | inr o => exact (opLiftsMem lay ρ L (.inr o) rfl).follows lay ρ L
  | inl o =>
    intro args
    have h := Core.opFollowsMem lay (fun n => ρ (.inl n)) L o (HVector.ofSum args)
    exact ⟨(h.1.mapResult HVector.toSum).mapActs _, h.2.1.mapActs _,
      fun ok => (h.2.2 ok).mapActs _⟩

omit [WorkItem] in
/-- Only the core's indirect call picks its callee, and it is not a volatile access. -/
theorem opVolatile_of_picked (op : CoreGpu.Op) (hc : callee? op = some .picked) :
    opVolatile op = false := by
  cases op with
  | inr => nomatch hc
  | inl o => exact Core.Op.isVolatile_of_picked o hc

omit [WorkItem] in
theorem nonterminator_of_volatile (op : CoreGpu.Op) (h : opVolatile op = true) :
    isTerminator op = false := by
  cases op with
  | inr => cases h
  | inl o => cases o <;> first | rfl | cases h

/-- Refinement of a volatile core operation carries over to the sum under
the same grant agreement, with injected values and acts. -/
theorem traceOpMonotone (op : CoreGpu.Op) (hc : callee? op = none) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    OpTraceMonotone (B := DialectTrace.Acts CoreGpu) (σ := TraceState N (unitsOf lay))
      op ((traceAgree lay ρ).operation op) := by
  cases quiet : opVolatile op
  · have hm := OpTraceMonotone.ofLift lay ρ L (opLiftsMem lay ρ L op quiet) (ordinary_memMonotone op hc lay ρ L)
    intro xs ys h
    exact ⟨fun ht s t hs _ => (hm xs ys h).1 ht s t hs trivial, (hm xs ys h).2⟩
  · have hn := nonterminator_of_volatile op quiet
    cases op with
    | inr => cases quiet
    | inl o =>
      letI := DialectTrace.traceAt (d := CoreDialect) lay (fun n => ρ (.inl n)) L
      intro xs ys h
      refine ⟨?_, fun ht => absurd ht (by simp [hn])⟩
      intro ht s t hs hg e' he'
      have hm := (Core.traceOpMonotone lay (fun n => ρ (.inl n)) L o hc
        (HVector.ofSum xs) (HVector.ofSum ys) ((Dialect.sum.forall₂_refines_ofSum xs ys).2 h)).1 ht s t hs
      change o.volatileAgree _ (xs.toDVals.map coreVal) s (ys.toDVals.map coreVal) t at hg
      rw [coreVal_ofSum, coreVal_ofSum] at hg
      obtain ⟨z', hz', rfl⟩ := (TraceM.inject_iff HVector.toSum Act.inl _ _ _).1 he'
      obtain ⟨z, hz, hr⟩ := hm hg z' hz'
      letI : HRefinement (DialectTrace.Acts CoreGpu) (DialectTrace.Acts CoreGpu) := inferInstance
      have injectAct : ∀ {a b : DialectTrace.Acts CoreDialect}, a ⊑ b →
          (Act.inl a : DialectTrace.Acts CoreGpu) ⊑ (Act.inl b : DialectTrace.Acts CoreGpu) :=
        fun h => ⟨.inl h.1, congrArg Sum.inl h.2⟩
      refine ⟨_, (TraceM.inject_iff HVector.toSum Act.inl _ _ _).2 ⟨_, hz, rfl⟩,
        hr.inject (A := DialectTrace.Acts CoreDialect) (B := DialectTrace.Acts CoreGpu)
          HVector.toSum Act.inl (fun ha => ?_) injectAct⟩
      rw [← Dialect.sum.forall₂_refines_ofSum, HVector.ofSum_toSum, HVector.ofSum_toSum]
      exact ha

/-- Each operation of the sum is monotone under its own input guard. -/
theorem traceOpsMonotone (g : Func CoreGpu) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    g.TraceOpsMonotone (DialectTrace.Acts CoreGpu) (TraceState N (unitsOf lay)) (traceAgree lay ρ) :=
  fun _ _ o _ => ⟨traceOpMonotone lay ρ L o.op, fun _ g _ => extCall_monotone lay ρ L g _ _,
    fun hc => ⟨OpTracePickMonotone.ofLift lay ρ L (opLiftsMem lay ρ L o.op (opVolatile_of_picked o.op hc))
      (ordinary_memPickMonotone o.op hc lay ρ L), fun _ g => extCall_monotone lay ρ L g _ _⟩⟩

/-- At fixed world answers every operation has finitely many outcomes. -/
theorem opsTraceFinite :
    letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
    OpsTraceFinite CoreGpu (DialectTrace.Event CoreGpu) (DialectTrace.Answer CoreGpu)
      (TraceState N (unitsOf lay)) := by
  letI := DialectMemDenote.denoteAt (d := CoreGpu) lay ρ L
  letI := DialectTrace.traceAt (d := CoreGpu) lay ρ L
  have hm := ordinary_opsFinite lay ρ L
  refine ⟨fun op hc args => ?_, extCall_finite lay ρ L, fun op hop ok args => ?_⟩
  rotate_left
  · rw [← (opLiftsMem lay ρ L op (opVolatile_of_picked op hop) args).2.2 ok]
    exact FinitelyMany.liftMem (hm.2.1 op hop ok args)
  cases quiet : opVolatile op
  · rw [← (opLiftsMem lay ρ L op quiet args).1, ← (opLiftsMem lay ρ L op quiet args).2.1]
    exact ⟨fun ht => FinitelyMany.liftMem ((hm.1 op hc args).1 ht),
      fun ht => FinitelyMany.liftMem ((hm.1 op hc args).2 ht)⟩
  · have hn := nonterminator_of_volatile op quiet
    cases op with
    | inr => cases quiet
    | inl o =>
      exact ⟨fun ht => TraceFinitelyMany.injectLeft HVector.toSum
        (((Core.opsTraceFinite lay (fun n => ρ (.inl n)) L).1 o hc (HVector.ofSum args)).1 ht),
        fun ht => absurd ht (by simp [hn])⟩

/-- Refined arguments give refining observable runs when the entry guard
can keep the two calls' escaped lists equal at each declaration and at each
volatile store, whose stored values must grant the same handles. -/
theorem trace_args_isRefinedBy (M : Module CoreGpu) (f : Func CoreGpu)
    {a a' : HVector toType (f.params.map (·.2))} (h : a.Forall₂ TyRefinement.IsRefinedBy a')
    (entry : letI := DialectTrace.stepAt (d := CoreGpu) lay ρ L
      let s := TraceState.init (RunItems.start CoreGpu lay ρ L)
      f.GuardedEntry (DialectTrace.Acts CoreGpu) (traceAgree lay ρ) M M
        a.toDVals s a'.toDVals s) :
    traceObservable (f.observedRuns lay ρ L μ M a) ⊑
      traceObservable (f.observedRuns lay ρ L μ M a') :=
  Func.traceRuns_isRefinedBy_of_traceRunsFrom lay ρ L μ _ isRefinedBy_trans
    (Func.traceRunsFrom_isRefinedBy_of_args lay ρ L traceHooksLaws (opsTraceFinite lay ρ L)
      (fun g _ => traceOpsMonotone lay ρ L g) (traceOpsMonotone lay ρ L f)
      h (TraceState.isRefinedBy_refl _) entry)

/-- The guarded refined-argument theorem at every world. -/
theorem trace_args_isRefinedBy_world (M : Module CoreGpu) (f : Func CoreGpu)
    {a a' : HVector toType (f.params.map (·.2))} (h : a.Forall₂ TyRefinement.IsRefinedBy a')
    (entry : letI := DialectTrace.stepAt (d := CoreGpu) lay ρ L
      let s := TraceState.init (RunItems.start CoreGpu lay ρ L)
      f.GuardedEntry (DialectTrace.Acts CoreGpu) (traceAgree lay ρ) M M
        a.toDVals s a'.toDVals s) :
    ∀ w t, (traceObservable (f.observedRuns lay ρ L μ M a')).atWorld w t →
      ∃ s, traceObservable (f.observedRuns lay ρ L μ M a) s ∧ s ⊑ t :=
  TBehaviour.isRefinedBy_iff_world.1 (trace_args_isRefinedBy lay ρ L μ M f h entry)

/-- Replacing a callee preserves guarded callers when the new callee refines
the old at each identical argument vector and traced state. -/
theorem trace_replaceBody_isRefinedBy_of_from (hM : M.Valid) (ht : t ∈ M.tables)
    {g : Func CoreGpu} (hg : g ∈ t.funcs) (b : Region CoreGpu)
    (hU : ∀ g' ∈ (M.nest t).funcs, Core.copyFree g' = true)
    (h : g.traceRunsFrom lay ρ L (M.nest t) ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L ((M.nest t).replaceBody g.name b))
    (hf : f ∈ t.funcs)
    (entries : letI := DialectTrace.stepAt (d := CoreGpu) lay ρ L
      ∀ a : HVector toType (f.params.map (·.2)), f.name ≠ g.name →
        let s := TraceState.init (RunItems.start CoreGpu lay ρ L)
        f.GuardedEntry (DialectTrace.Acts CoreGpu) (traceAgree lay ρ) (M.nest t)
          ((M.nest t).replaceBody g.name b) a.toDVals s a.toDVals s
          (fun callee v u v' u' => callee.GuardedEntry (DialectTrace.Acts CoreGpu)
            (traceAgree lay ρ) (M.nest t) (M.nest t) v u v' u')) :
    f.observedRuns lay ρ L μ (M.nest t) ⊑
      (f.replaceBody g.name b).observedRuns lay ρ L μ ((M.nest t).replaceBody g.name b) :=
  Func.traceRuns_replaceBody_isRefinedBy lay ρ L μ _ traceHooksLaws
    (opsTraceFinite lay ρ L) (fun g _ => traceOpsMonotone lay ρ L g) isRefinedBy_refl
    isRefinedBy_trans event_isRefinedBy_trans (hM.nest ht).symbolsUnique hg b (.inl (traceHooksDefaultOn hU))
    h hf entries

/-- The guarded replacement theorem at every world. -/
theorem trace_replaceBody_isRefinedBy_of_from_world (hM : M.Valid) (ht : t ∈ M.tables)
    {g : Func CoreGpu} (hg : g ∈ t.funcs) (b : Region CoreGpu)
    (hU : ∀ g' ∈ (M.nest t).funcs, Core.copyFree g' = true)
    (h : g.traceRunsFrom lay ρ L (M.nest t) ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L ((M.nest t).replaceBody g.name b))
    (hf : f ∈ t.funcs)
    (entries : letI := DialectTrace.stepAt (d := CoreGpu) lay ρ L
      ∀ a : HVector toType (f.params.map (·.2)), f.name ≠ g.name →
        let s := TraceState.init (RunItems.start CoreGpu lay ρ L)
        f.GuardedEntry (DialectTrace.Acts CoreGpu) (traceAgree lay ρ) (M.nest t)
          ((M.nest t).replaceBody g.name b) a.toDVals s a.toDVals s
          (fun callee v u v' u' => callee.GuardedEntry (DialectTrace.Acts CoreGpu)
            (traceAgree lay ρ) (M.nest t) (M.nest t) v u v' u')) :
    ∀ a w t', (traceObservable ((f.replaceBody g.name b).observedRuns lay ρ L μ
        ((M.nest t).replaceBody g.name b) a)).atWorld w t' →
      ∃ s, traceObservable (f.observedRuns lay ρ L μ (M.nest t) a) s ∧ s ⊑ t' :=
  FuncTraceRuns.isRefinedBy_iff_world.1
    (trace_replaceBody_isRefinedBy_of_from lay ρ L μ hM ht hg b hU h hf entries)

end Koan.Gpu
