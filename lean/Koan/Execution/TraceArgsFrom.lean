import Koan.Execution.TraceRunsFrom
import Koan.Execution.TraceCalleeDiverge
import Koan.Execution.TraceGuardInstances
import Koan.Execution.TraceHooksLaws
import Koan.Execution.TraceEntryGood

/-!
# Guarded refinement over traced runs from a given traced state

A matching return or UB follows the finite path. Silent divergence and an
infinite stream of events follow the target one move at a time. Both proofs
start at the function's entry in the same guard. Within one module every
callee is shared, so the same engine proves refinement in the arguments.
-/

namespace Koan

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectTrace d] {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem d → N) (L : RunItems) [TyRefinement d.Ty] {M M' : Module d}
  {f : Func d} {a a' : HVector toType (f.params.map (·.2))} {s s' : TraceState N (unitsOf lay)}

variable {agree : TraceAgree d (TraceState N (unitsOf lay))}
  {atCall : Func d → CallInputRel d (TraceState N (unitsOf lay))}

/-- A path of a function's traced run in the target that is done is allowed
at some budget by its traced run in the source, from arguments and a traced
state that the target's refine, when every call names the same function in
both modules or a traced black box, and every op with no callee of the function
and of the source module's functions is monotone
in the traced layer under the agreement supplied by the guard. -/
theorem Func.traceRunsFrom_tAllowed (hooks : TraceHooksLaws d)
    (h293 : TraceHooksDefaultOn (f :: M.funcs ++ M'.funcs) ∨ ∀ x, M.func? x = M'.func? x)
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (hcalls : letI := DialectTrace.stepAt (d := d) lay ρ L
      TraceCallsRefined (DialectTrace.Acts d) N (unitsOf lay) M M' atCall)
    (hf : letI := DialectTrace.traceAt (d := d) lay ρ L
      f.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (ha : a.Forall₂ TyRefinement.IsRefinedBy a') (hs : s ⊑ s')
    (entry : letI := DialectTrace.stepAt (d := d) lay ρ L
      f.GuardedEntry (DialectTrace.Acts d) agree M M' a.toDVals s a'.toDVals s' atCall) {n : Nat}
    {body : List (Operation d)} {env' : Env d} (hen' : f.enter a'.toDVals = .ok (body, env'))
    {e' : TraceEnd (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay))
      (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : letI := DialectTrace.stepAt (d := d) lay ρ L
      Func.traceCall (Step (DialectTrace.Acts d)) M' n f a'.toDVals body s' e') :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    ∃ env, f.enter a.toDVals = .ok (body, env) ∧
      TAllowed (fun N => Func.traceCall (Step (DialectTrace.Acts d)) M N f a.toDVals body s) e' := by
  letI := DialectTrace.stepAt (d := d) lay ρ L
  have hmono' := fun g hg => Func.TraceOpsMonotone.stepAt lay ρ L (hmono g hg)
  have hf' := Func.TraceOpsMonotone.stepAt lay ρ L hf
  have hm := TraceHooksMonotone.stepAt lay ρ L hooks.monotone
  obtain ⟨env, hen, -⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy ha) hen'
  obtain ⟨G, hG, initial⟩ := entry
  exact ⟨env, hen, Func.traceCall_tAllowed hm And.right (HVector.toDVals_isRefinedBy ha) hs
    (fun t u e t' u' e' hE hE' he hu e₀ he₀ => Func.traceOps_tAllowed hm And.left
      (TraceHooksDefaultOn.or_stepAt lay ρ L h293) hmono' hcalls hG n f e e' body u u' hf'
      (hf'.enter hen') he hu (initial _ _ t u e t' u' e' hen' hE hE' he hu) e₀ he₀) he'⟩

/-- Each return of a function's traced runs from a traced state in the
target is allowed by its traced runs in the source, from arguments and a
traced state that the target's refine: by UB after acts that it first shows,
refined, or by a return after acts that its own refine one by one, of values
and a traced state that its own refine. -/
theorem Func.traceRunsFrom_ret_allowed (hooks : TraceHooksLaws d)
    (h293 : TraceHooksDefaultOn (f :: M.funcs ++ M'.funcs) ∨ ∀ x, M.func? x = M'.func? x)
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (hcalls : letI := DialectTrace.stepAt (d := d) lay ρ L
      TraceCallsRefined (DialectTrace.Acts d) N (unitsOf lay) M M' atCall)
    (hf : letI := DialectTrace.traceAt (d := d) lay ρ L
      f.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (ha : a.Forall₂ TyRefinement.IsRefinedBy a') (hs : s ⊑ s')
    (entry : letI := DialectTrace.stepAt (d := d) lay ρ L
      f.GuardedEntry (DialectTrace.Acts d) agree M M' a.toDVals s a'.toDVals s' atCall) {tr : List (DialectTrace.Acts d)}
    {o' : List (DVal d) × TraceState N (unitsOf lay)}
    (h : traceObservable (f.traceRunsFrom lay ρ L M' (a', s')) (.ret tr o')) :
    ∃ t, traceObservable (f.traceRunsFrom lay ρ L M (a, s)) t ∧ t ⊑ (.ret tr o' : TOutcome _ _) := by
  letI := DialectTrace.stepAt (d := d) lay ρ L
  obtain ⟨vs', s₁'⟩ := o'
  obtain ⟨n, mt', hx, rfl⟩ := h
  obtain ⟨body, env', hen', k', he'⟩ := Func.traceFrom_ret_iff.1 hx
  obtain ⟨env, hen, hm⟩ := Func.traceRunsFrom_tAllowed lay ρ L hooks h293 hmono hcalls hf ha hs entry hen' he'
  rcases hm with ⟨N, r, mt, hN, hle⟩ | ⟨N, vs, k, mt, s₁, hN, hvs, hmt, hs₁⟩
  · exact ⟨.ub (Step.actsOf mt) r, ⟨N, mt, Func.traceFrom_ub_iff.2 ⟨_, _, hen, hN⟩, rfl⟩,
      hle.getElem?⟩
  · exact ⟨.ret (Step.actsOf mt) (vs, s₁), ⟨N, mt, Func.traceFrom_ret_iff.2 ⟨_, _, hen, k, hN⟩, rfl⟩,
      hmt, hvs, hs₁⟩

/-- Each UB of a function's traced runs from a traced state in the target is
allowed by UB of its traced runs in the source, from arguments and a traced
state that the target's refine, after acts that it first shows, refined. -/
theorem Func.traceRunsFrom_ub_allowed (hooks : TraceHooksLaws d)
    (h293 : TraceHooksDefaultOn (f :: M.funcs ++ M'.funcs) ∨ ∀ x, M.func? x = M'.func? x)
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (hcalls : letI := DialectTrace.stepAt (d := d) lay ρ L
      TraceCallsRefined (DialectTrace.Acts d) N (unitsOf lay) M M' atCall)
    (hf : letI := DialectTrace.traceAt (d := d) lay ρ L
      f.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (ha : a.Forall₂ TyRefinement.IsRefinedBy a') (hs : s ⊑ s')
    (entry : letI := DialectTrace.stepAt (d := d) lay ρ L
      f.GuardedEntry (DialectTrace.Acts d) agree M M' a.toDVals s a'.toDVals s' atCall) {tr : List (DialectTrace.Acts d)}
    {r' : String} (h : traceObservable (f.traceRunsFrom lay ρ L M' (a', s')) (.ub tr r')) :
    ∃ t, traceObservable (f.traceRunsFrom lay ρ L M (a, s)) t ∧
      t ⊑ (.ub tr r' : TOutcome (DialectTrace.Acts d) (List (DVal d) × TraceState N (unitsOf lay))) := by
  letI := DialectTrace.stepAt (d := d) lay ρ L
  obtain ⟨n, mt', hx, rfl⟩ := h
  obtain ⟨body, env', hen', he'⟩ := Func.traceFrom_ub_iff.1 hx
  obtain ⟨env, hen, ⟨N, r, mt, hN, hle⟩⟩ :=
    Func.traceRunsFrom_tAllowed lay ρ L hooks h293 hmono hcalls hf ha hs entry hen' he'
  exact ⟨.ub (Step.actsOf mt) r, ⟨N, mt, Func.traceFrom_ub_iff.2 ⟨_, _, hen, hN⟩, rfl⟩,
    hle.getElem?⟩

/-- A stream refined by a closed stream is closed. -/
theorem Stream.IsRefinedBy.closed {A : Type} [HRefinement A A] {S T : Nat → Option A}
    (h : Stream.IsRefinedBy S T) (hT : Stream.Closed T) : Stream.Closed S := fun i hi => by
  have h₁ : (T (i + 1)).isSome := by
    cases hs : T (i + 1) with
    | none => rw [(h (i + 1)).1.2 hs] at hi; cases hi
    | some _ => rfl
  have h₂ := hT i h₁
  cases hs : S i with
  | none => rw [(h i).1.1 hs] at h₂; cases h₂
  | some _ => rfl

/-- Refinement of traced runs from given traced states, for a dialect whose ops
show events, when every call names the same function in both modules or a
traced black box: on arguments that refine others, a poison by any value, and
from a traced state that refines another, the traced runs of a function in the
target refine its traced runs in the source on those others, the traced state
each return ends in included, divergence, silent and with acts forever,
included. The entry guard supplies agreement at declarations and the entry
condition at changed callees. It asks that every op with no callee of the
function and of the source module's functions be monotone in the traced layer,
and that every op have finitely many outcomes given the world's answers. -/
theorem Func.traceRunsFrom_isRefinedBy_of_calls (hooks : TraceHooksLaws d)
    (h293 : TraceHooksDefaultOn (f :: M.funcs ++ M'.funcs) ∨ ∀ x, M.func? x = M'.func? x)
    (hfin : letI := DialectTrace.traceAt (d := d) lay ρ L
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay)))
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (hcalls : letI := DialectTrace.stepAt (d := d) lay ρ L
      TraceCallsRefined (DialectTrace.Acts d) N (unitsOf lay) M M' atCall)
    (hf : letI := DialectTrace.traceAt (d := d) lay ρ L
      f.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    {a a' : HVector toType (f.params.map (·.2))} (ha : a.Forall₂ TyRefinement.IsRefinedBy a')
    {s s' : TraceState N (unitsOf lay)} (hs : s ⊑ s')
    (entry : letI := DialectTrace.stepAt (d := d) lay ρ L
      f.GuardedEntry (DialectTrace.Acts d) agree M M' a.toDVals s a'.toDVals s' atCall := by
        solve_by_elim -synthAssignedInstances only [@Func.GuardedEntry.always]) :
    traceObservable (f.traceRunsFrom lay ρ L M (a, s)) ⊑
      traceObservable (f.traceRunsFrom lay ρ L M' (a', s')) := by
  letI := DialectTrace.stepAt (d := d) lay ρ L
  have div : ∀ t' : TOutcome (DialectTrace.Acts d) (List (DVal d) × TraceState N (unitsOf lay)),
      t'.Diverges → traceObservable (f.traceRunsFrom lay ρ L M' (a', s')) t' →
      ∃ t, traceObservable (f.traceRunsFrom lay ρ L M (a, s)) t ∧ t ⊑ t' := by
    intro t' hdiv ht'
    have hsil := TraceHooksSilent.stepAt lay ρ L hooks.silent
    have hfinH := TraceHooksFinite.stepAt hooks.finite lay ρ L
    have hm := TraceHooksMonotone.stepAt lay ρ L hooks.monotone
    obtain ⟨K, hK⟩ := TShows.ofObservable ht' hdiv
    obtain ⟨mt₀, hmt₀, -⟩ := hK 0
    obtain ⟨body, env₀', -, hen', -⟩ := Func.traceFrom_exhausted_iff.1 hmt₀
    obtain ⟨u', env', hE', hgood⟩ := TGood.entry hsil hfinH hen' (TGood.ofShows hK)
    obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy ha) hen'
    have hcl := TOutcome.act?_closed hdiv
    rcases Func.TEnters.allowed (M := M) hm (HVector.toDVals_isRefinedBy ha) hs hE' with
      ⟨r, t, hub, hp⟩ | ⟨t, u, env, hE, -, hu, henv⟩
    · refine ⟨.ub (Step.actsOf t) r, ⟨0, t, Func.traceFrom_ub_iff.2 ⟨body, genv, hen, hub 0 _⟩, rfl⟩,
        ?_⟩
      have := Stream.ShowsRefined.of_prefix (Step.actsOf_isRefinedPrefix hp) t'.act?
      rw [show Step.actsOf ([] : List (Step (DialectTrace.Acts d))) = [] from rfl, Stream.cat_nil] at this
      exact this
    obtain rfl := hE.silent hsil
    have hf' := Func.TraceOpsMonotone.stepAt lay ρ L hf
    obtain ⟨G, hG, initial⟩ := entry
    have hc : TCfg.Follows (DialectTrace.Acts d) ⟨f, env, body, u⟩ ⟨f, env', body, u'⟩ agree G :=
      ⟨⟨rfl, rfl, henv, hu⟩, hf', hf'.enter hen, initial _ _ _ _ _ _ _ _ hen' hE hE' henv hu⟩
    rcases hc.allows_of_good hsil hfinH hm
        ((TraceHooksDefaultOn.or_stepAt lay ρ L h293).imp_left And.left)
        (DialectTrace.stepAt_oneStep lay ρ L)
        (OpsTraceFinite.stepAt lay ρ L hfin)
        (fun g hg => Func.TraceOpsMonotone.stepAt lay ρ L (hmono g hg)) hcalls hG hcl hgood with
      ⟨n, r, mt, hub, hsr⟩ | ⟨S, K₀, hS, hr⟩
    · exact ⟨.ub (Step.actsOf mt) r, ⟨n, mt, Func.traceFrom_ub_iff.2
        ⟨body, genv, hen, Func.traceCall_of_enters_ub hE hub⟩, rfl⟩, hsr⟩
    · have hS' := hS.mono fun n mt h => (TCfg.exh_iff_traceFrom (M := M) hen n mt).2
        ⟨[], u, env, mt, hE, h, rfl⟩
      obtain ⟨t₀, ht₀, hdiv₀, hact⟩ := hS'.toObservable (hr.closed hcl)
      refine ⟨t₀, ht₀, TOutcome.isRefinedBy_of_stream hdiv₀ hdiv fun i => ?_⟩
      rw [hact i]
      exact hr i
  intro t' ht'
  cases t' with
  | ret tr o => exact Func.traceRunsFrom_ret_allowed lay ρ L hooks h293 hmono hcalls hf ha hs entry ht'
  | ub tr r => exact Func.traceRunsFrom_ub_allowed lay ρ L hooks h293 hmono hcalls hf ha hs entry ht'
  | diverge tr => exact div _ trivial ht'
  | reacts T => exact div _ trivial ht'

/-- Refining arguments and traced states give refining behaviours in one
module when the function entries are guarded, external calls are monotone
under the guard's agreement, and outcomes are finite given the world's
answers. All lookups agree, so the proof specializes the theorem for
refined calls without requiring a black box. -/
theorem Func.traceRunsFrom_isRefinedBy_of_args (hooks : TraceHooksLaws d)
    (hfin : letI := DialectTrace.traceAt (d := d) lay ρ L
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay)))
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (hf : letI := DialectTrace.traceAt (d := d) lay ρ L
      f.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (ha : a.Forall₂ TyRefinement.IsRefinedBy a') (hs : s ⊑ s')
    (entry : letI := DialectTrace.stepAt (d := d) lay ρ L
      f.GuardedEntry (DialectTrace.Acts d) agree M M a.toDVals s a'.toDVals s' := by
        solve_by_elim -synthAssignedInstances only [@Func.GuardedEntry.always]) :
    traceObservable (f.traceRunsFrom lay ρ L M (a, s)) ⊑
      traceObservable (f.traceRunsFrom lay ρ L M (a', s')) :=
  Func.traceRunsFrom_isRefinedBy_of_calls lay ρ L hooks (.inr fun _ => rfl) hfin hmono
    ⟨fun _ => .inl rfl, fun _ _ _ h => h, fun _ _ _ h => h⟩ hf ha hs entry

end Koan
