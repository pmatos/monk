import Koan
import KoanRef

/-!
G0's check on the Lean side, for congruence in the callee over traced runs with
divergence (ADR-2026-11-03-0600, `docs/decisions/semantics-m1-trace-refinement.md`),
split from `KoanTest.G0` by subject. Each statement below is made of an
arbitrary dialect `d` with the spec's own proof, so it builds only while
those stay parameterized over the dialect. `scripts/check_g0.py` checks this
file as it checks the other files of `KoanTest/G0/`.

They restate the engine of congruence in the callee for a dialect whose ops
show events, divergence included (stage 3c-2 of pmatos/funk#233), under the human's
ruling of 2026-11-20 that each op has finitely many outcomes given the world's
answers: the traced runs of a function refine across modules whose calls are
refined, and replacing a callee's body by one that refines it refines every
function, from given traced states and from the memories a run starts
with. For a dialect whose ops show no event, the bridge from runs with
memory to traced runs from a traced state is restated too (stage 3c-2b).
Each asks the laws of what the dialect's calls do at the places of a
signature (`TraceHooksLaws`), and, until #293 lets a black box speak of tail
calls, that they do the default at the places of the modules' functions
(`TraceHooksDefaultOn`) or that both modules name the same functions.
-/

namespace KoanTest.G0

open Koan Koan.Memory

/-- For every function of every dialect whose ops show events, are monotone
in the traced layer and have finitely many outcomes given the world's
answers, its traced runs from a traced state in a target module whose calls
refine the source's, on arguments that refine others, refine its traced runs
in the source from a pair of entries in a guard for external calls, operations and black boxes,
divergence included. -/
theorem traceRunsFrom_isRefinedBy_of_calls (d : Dialect) [TyDenote d.Ty] [DecidableEq d.Ty]
    [DialectSignature d] [DialectCall d] [DialectEffects d] [DialectTrace d]
    [TyRefinement d.Ty]
    {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems)
    {M M' : Module d} {f : Func d}
    (agree : TraceAgree d (TraceState N (unitsOf lay)))
    (hooks : TraceHooksLaws d)
    (hfin : letI := DialectTrace.traceAt (d := d) lay ρ L
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay)))
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (atCall : Func d → CallInputRel d (TraceState N (unitsOf lay)))
    (hcalls : letI := DialectTrace.stepAt (d := d) lay ρ L
      TraceCallsRefined (DialectTrace.Acts d) N (unitsOf lay) M M' atCall)
    (hf : letI := DialectTrace.traceAt (d := d) lay ρ L
      f.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (h293 : TraceHooksDefaultOn (f :: M.funcs ++ M'.funcs) ∨ ∀ x, M.func? x = M'.func? x)
    {a a' : HVector toType (f.params.map (·.2))} (ha : a.Forall₂ TyRefinement.IsRefinedBy a')
    {s s' : TraceState N (unitsOf lay)} (hs : s ⊑ s')
    (entry : letI := DialectTrace.stepAt (d := d) lay ρ L
      f.GuardedEntry (DialectTrace.Acts d) agree M M' a.toDVals s a'.toDVals s' atCall) :
    traceObservable (f.traceRunsFrom lay ρ L M (a, s)) ⊑
      traceObservable (f.traceRunsFrom lay ρ L M' (a', s')) :=
  Func.traceRunsFrom_isRefinedBy_of_calls lay ρ L hooks
    h293 hfin hmono hcalls hf ha hs entry

/-- For every dialect whose ops show events, replacing the body of a function
`@g` of a module whose symbols are unique with one under which `@g`, run in
the new module from given traced states, refines `@g` in the old, refines
every function at an input whose caller and selected callee entries are guarded,
divergence included. -/
theorem traceRunsFrom_replaceBody_isRefinedBy_at (d : Dialect) [TyDenote d.Ty] [DecidableEq d.Ty]
    [DialectSignature d] [DialectCall d] [DialectEffects d] [DialectTrace d]
    [TyRefinement d.Ty]
    {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems)
    {M : Module d} {f : Func d}
    (agree : TraceAgree d (TraceState N (unitsOf lay)))
    (hooks : TraceHooksLaws d)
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
      f.name ≠ g.name → f.GuardedEntry (DialectTrace.Acts d) agree M (M.replaceBody g.name b)
        p.1.toDVals p.2 p.1.toDVals p.2 (fun callee a s a' s' =>
          callee.GuardedEntry (DialectTrace.Acts d) agree M M a s a' s')) :
    traceObservable (f.traceRunsFrom lay ρ L M p) ⊑
      traceObservable ((f.replaceBody g.name b).traceRunsFrom lay ρ L (M.replaceBody g.name b) p) :=
  Func.traceRunsFrom_replaceBody_isRefinedBy_at lay ρ L hooks hfin hmono
    hrefl htrans htransE hnd hg b h293 h hf p entry

/-- For every dialect whose ops show events, the same replacement refines every
guarded caller over its traced runs, divergence included. -/
theorem traceRuns_replaceBody_isRefinedBy_of_traceFinite (d : Dialect) [TyDenote d.Ty] [DecidableEq d.Ty]
    [DialectSignature d] [DialectCall d] [DialectEffects d] [DialectTrace d]
    [TyRefinement d.Ty]
    [TyPointers d.Ty] {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : DialectEffects.Mem d → N) (L : RunItems) (μ : Nat → N) (ar : AddrRule) {M : Module d}
    {f : Func d}
    {agree : TraceAgree d (TraceState N (unitsOf lay))}
    (hooks : TraceHooksLaws d)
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
          (fun callee v u v' u' => callee.GuardedEntry (DialectTrace.Acts d) agree M M v u v' u')) :
    f.traceRuns lay ρ L μ ar M ⊑
      (f.replaceBody g.name b).traceRuns lay ρ L μ ar (M.replaceBody g.name b) :=
  Func.traceRuns_replaceBody_isRefinedBy lay ρ L μ ar hooks hfin hmono
    hrefl htrans htransE hnd hg b h293 h hf entries

/-- For every dialect whose traced semantics lifts its semantics with memory,
a function's runs from the memories of a traced state that refine
another's give traced runs from that state that refine the other's, the
traced state each return ends in included. -/
theorem traceRunsFrom_isRefinedBy_of_memRunsFrom (d : Dialect) [TyDenote d.Ty] [DecidableEq d.Ty]
    [DialectSignature d] [DialectCall d] [DialectEffects d] [DialectMemDenote d] [TyRefinement d.Ty]
    [DialectTrace d] [LiftsMem d] {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N) (L : RunItems)
    {M M' : Module d} {f f' : Func d} {a : HVector toType (f.params.map (·.2))}
    {a' : HVector toType (f'.params.map (·.2))} {s : TraceState N (unitsOf lay)}
    (h : letI := DialectMemDenote.denoteAt (d := d) lay ρ L
      observable (f.memRunsFrom M (a, s.mem)) ⊑ observable (f'.memRunsFrom M' (a', s.mem))) :
    traceObservable (f.traceRunsFrom lay ρ L M (a, s)) ⊑
      traceObservable (f'.traceRunsFrom lay ρ L M' (a', s)) :=
  Func.traceRunsFrom_isRefinedBy_of_memRunsFrom lay ρ L h

end KoanTest.G0
