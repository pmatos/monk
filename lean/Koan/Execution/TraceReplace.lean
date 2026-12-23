import Koan.Execution.TraceCallsAllowed
import Koan.Execution.TraceArgsFrom

/-!
# Returns, UB and calls of a replaced function

A return from the initial state exposes the returned values, and the
memories, escaped allocations and exported globals at the end. UB keeps the same marked trace. This
transfers the finite observations of runs from a traced state to whole runs.

When a module has unique symbols, replacing one body preserves every other
lookup. For the changed callee, the caller's guard supplies inputs with an
entry guard in the old module. Refined arguments compare the old function
on those two inputs. The replacement hypothesis then compares the old and
new functions on the same second input. Transitivity gives the black box.
-/

namespace Koan

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectEffects d] [DialectTrace d] {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (ρ : DialectEffects.Mem d → N) (L : RunItems) [TyRefinement d.Ty] {M M' : Module d}
  {f : Func d} {a a' : HVector toType (f.params.map (·.2))} {s s' : TraceState N (unitsOf lay)}

/-! # From the memories a run starts with -/

variable (μ : Nat → N) (ar : AddrRule)

omit [TyRefinement d.Ty] in
/-- A return of a function's traced runs is a return of its traced runs from
the memories the run starts with and nothing escaped, seen at its end; and
each such return is one. -/
theorem Func.traceRuns_ret_iff_from {n : Nat} {mt : List (Step (DialectTrace.Acts d))}
    {o : End (unitsOf lay) μ ar (List (DVal d))} :
    f.traceRuns lay ρ L μ ar M a n (.ok (.ok (.ret o), mt)) ↔
      ∃ vs s₁, f.traceRunsFrom lay ρ L M (a, TraceState.init (RunItems.start d lay ρ L)) n
          (.ok (.ok (.ret (vs, s₁)), mt)) ∧
        o = ⟨vs, s₁.mem, s₁.escaped, L.globalRoots d ρ⟩ := by
  constructor
  · rintro ⟨e, he, ho⟩
    match e, he, ho with
    | .ok (.ok (.ret vs), _, s₁), he, ho =>
      cases ho
      exact ⟨vs, s₁, ⟨_, he, rfl⟩, rfl⟩
    | .ok (.ok .fuelExhausted, _, _), _, ho | .ok (.error _, _, _), _, ho | .error _, _, ho =>
      cases ho
  · rintro ⟨vs, s₁, ⟨e, he, ho⟩, rfl⟩
    match e, he, ho with
    | .ok (.ok (.ret _), _, _), he, ho =>
      cases ho
      exact ⟨_, he, rfl⟩
    | .ok (.ok .fuelExhausted, _, _), _, ho | .ok (.error _, _, _), _, ho | .error _, _, ho =>
      cases ho

omit [TyRefinement d.Ty] in
/-- UB of a function's traced runs is UB of its traced runs from the memories
the run starts with and nothing escaped, after the same marked trace; and
each such UB is one. -/
theorem Func.traceRuns_ub_iff_from {n : Nat} {mt : List (Step (DialectTrace.Acts d))} {r : String} :
    f.traceRuns lay ρ L μ ar M a n (.error (r, mt)) ↔
      f.traceRunsFrom lay ρ L M (a, TraceState.init (RunItems.start d lay ρ L)) n
        (.error (r, mt)) := by
  constructor
  · rintro ⟨e, he, ho⟩
    match e, he, ho with
    | .error _, he, ho =>
      cases ho
      exact ⟨_, he, rfl⟩
    | .ok (.ok (.ret _), _, _), _, ho | .ok (.ok .fuelExhausted, _, _), _, ho
    | .ok (.error _, _, _), _, ho => cases ho
  · rintro ⟨e, he, ho⟩
    match e, he, ho with
    | .error _, he, ho =>
      cases ho
      exact ⟨_, he, rfl⟩
    | .ok (.ok (.ret _), _, _), _, ho | .ok (.ok .fuelExhausted, _, _), _, ho
    | .ok (.error _, _, _), _, ho => cases ho

variable [TyPointers d.Ty] {a a' : HVector toType (f.params.map (·.2))}

/-- Each return of a function's traced runs in the target, on arguments that
refine others, a poison by any value, is allowed by its traced runs in the
source on those others: by UB after acts that it first shows, refined, or
by a return after acts that its own refine one by one, whose end of a
return its own refines, when every call names the same function in both
modules or a traced black box, and refinement of values is transitive. -/
theorem Func.traceRuns_calls_ret_allowed (hooks : TraceHooksLaws d)
    (h293 : TraceHooksDefaultOn (f :: M.funcs ++ M'.funcs) ∨ ∀ x, M.func? x = M'.func? x)
    (htrans : ∀ {t : d.Ty} {u v w : ⟦t⟧}, TyRefinement.IsRefinedBy u v →
      TyRefinement.IsRefinedBy v w → TyRefinement.IsRefinedBy u w)
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)))
    (hcalls : letI := DialectTrace.stepAt (d := d) lay ρ L
      TraceCallsRefined (DialectTrace.Acts d) N (unitsOf lay) M M')
    (hf : letI := DialectTrace.traceAt (d := d) lay ρ L
      f.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)))
    (ha : a.Forall₂ TyRefinement.IsRefinedBy a') {tr : List (DialectTrace.Acts d)}
    {o' : End (unitsOf lay) μ ar (List (DVal d))}
    (h : traceObservable (f.traceRuns lay ρ L μ ar M' a') (.ret tr o')) :
    ∃ t, traceObservable (f.traceRuns lay ρ L μ ar M a) t ∧ t ⊑ (.ret tr o' : TOutcome _ _) := by
  letI := DialectTrace.stepAt (d := d) lay ρ L
  obtain ⟨n, mt', hx, rfl⟩ := h
  obtain ⟨vs', s₁', hx', rfl⟩ := (Func.traceRuns_ret_iff_from lay ρ L μ ar).1 hx
  obtain ⟨t, ht, hle⟩ := Func.traceRunsFrom_ret_allowed lay ρ L hooks h293 hmono hcalls hf ha
    (TraceState.isRefinedBy_refl _) Func.GuardedEntry.always ⟨n, mt', hx', rfl⟩
  match t, ht, hle with
  | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
    exact ⟨.ub tr r, ⟨N, mt, (Func.traceRuns_ub_iff_from lay ρ L μ ar).2 hN, htr⟩, hle⟩
  | .ret tr ⟨vs, s₁⟩, ⟨N, mt, hN, htr⟩, ⟨hmt, hvs, hs₁⟩ =>
    refine ⟨.ret tr ⟨vs, s₁.mem, s₁.escaped, L.globalRoots d ρ⟩,
      ⟨N, mt, (Func.traceRuns_ret_iff_from lay ρ L μ ar).2 ⟨vs, s₁, hN, rfl⟩, htr⟩, hmt, ?_⟩
    rw [hs₁.2]
    exact End.isRefinedBy_of_mem (List.isRefinedBy_trans (DVal.isRefinedBy_trans htrans)) _ hvs hs₁.1
  | .diverge _, _, hle | .reacts _, _, hle => exact (hle : False).elim

/-- Each UB of a function's traced runs in the target, on arguments that
refine others, a poison by any value, is allowed by UB of its traced runs in
the source on those others, after acts that it first shows, refined, when
every call names the same function in both modules or a traced black
box. -/
theorem Func.traceRuns_calls_ub_allowed (hooks : TraceHooksLaws d)
    (h293 : TraceHooksDefaultOn (f :: M.funcs ++ M'.funcs) ∨ ∀ x, M.func? x = M'.func? x)
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)))
    (hcalls : letI := DialectTrace.stepAt (d := d) lay ρ L
      TraceCallsRefined (DialectTrace.Acts d) N (unitsOf lay) M M')
    (hf : letI := DialectTrace.traceAt (d := d) lay ρ L
      f.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)))
    (ha : a.Forall₂ TyRefinement.IsRefinedBy a') {tr : List (DialectTrace.Acts d)} {r' : String}
    (h : traceObservable (f.traceRuns lay ρ L μ ar M' a') (.ub tr r')) :
    ∃ t, traceObservable (f.traceRuns lay ρ L μ ar M a) t ∧
      t ⊑ (.ub tr r' : TOutcome (DialectTrace.Acts d) (End (unitsOf lay) μ ar (List (DVal d)))) := by
  letI := DialectTrace.stepAt (d := d) lay ρ L
  obtain ⟨n, mt', hx, rfl⟩ := h
  obtain ⟨t, ht, hle⟩ := Func.traceRunsFrom_ub_allowed lay ρ L hooks h293 hmono hcalls hf ha
    (TraceState.isRefinedBy_refl _) Func.GuardedEntry.always ⟨n, mt', (Func.traceRuns_ub_iff_from lay ρ L μ ar).1 hx, rfl⟩
  match t, ht, hle with
  | .ub tr r, ⟨N, mt, hN, htr⟩, hle =>
    exact ⟨.ub tr r, ⟨N, mt, (Func.traceRuns_ub_iff_from lay ρ L μ ar).2 hN, htr⟩, hle⟩
  | .ret _ _, _, hle | .diverge _, _, hle | .reacts _, _, hle => exact (hle : False).elim

/-! # Replacing a callee's body -/

variable {agree : TraceAgree d (TraceState N (unitsOf lay))}

omit [TyPointers d.Ty] in
/-- In a module whose symbols are unique, the module with `@g`'s new body
runs each call in the traced layer as the module does, when `@g`, run in the
new module from given traced states, refines `@g` in the old: each symbol
other than `@g` names the same function in both, and `@g` is a traced black
box. It asks of the hooks what the traced refinement theorems ask
(`TraceHooksLaws`), and that every op with no callee of the old
module's functions be monotone in the traced layer, that every op have
finitely many outcomes given the world's answers, and that the refinement
of values and of events be transitive. -/
theorem Module.replaceBody_traceCallsRefined (hooks : TraceHooksLaws d)
    (hfin : letI := DialectTrace.traceAt (d := d) lay ρ L
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay)))
    (hmono : letI := DialectTrace.traceAt (d := d) lay ρ L
      ∀ g ∈ M.funcs, g.TraceOpsMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) agree)
    (htrans : ∀ {t : d.Ty} {u v w : ⟦t⟧}, TyRefinement.IsRefinedBy u v →
      TyRefinement.IsRefinedBy v w → TyRefinement.IsRefinedBy u w)
    (htransE : ∀ {e₁ e₂ e₃ : DialectTrace.Event d}, e₁ ⊑ e₂ → e₂ ⊑ e₃ → e₁ ⊑ e₃)
    (hnd : (M.funcs.map (·.name)).Nodup) {g : Func d} (hg : g ∈ M.funcs) (b : Region d)
    (h : g.traceRunsFrom lay ρ L M ⊑
      (g.replaceBody g.name b).traceRunsFrom lay ρ L (M.replaceBody g.name b))
    (atCall : Func d → CallInputRel d (TraceState N (unitsOf lay)) :=
      fun _ => ExtAgree.always)
    (oldEntry : letI := DialectTrace.stepAt (d := d) lay ρ L
      ∀ a s a' s', atCall g a s a' s' → g.GuardedEntry (DialectTrace.Acts d) agree M M a s a' s' := by
        intros
        solve_by_elim -synthAssignedInstances only [@Func.GuardedEntry.always]) :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    TraceCallsRefined (DialectTrace.Acts d) N (unitsOf lay) M (M.replaceBody g.name b) atCall := by
  letI := DialectTrace.stepAt (d := d) lay ρ L
  have hobs : ∀ {x y z : List (DVal d) × TraceState N (unitsOf lay)}, x ⊑ y → y ⊑ z → x ⊑ z :=
    fun h₁ h₂ => ⟨List.isRefinedBy_trans (DVal.isRefinedBy_trans htrans) h₁.1 h₂.1,
      TraceState.isRefinedBy_trans h₁.2 h₂.2⟩
  have bb : TraceBlackBox (A := DialectTrace.Acts d) (Mem := N) (unit := unitsOf lay) M
      (M.replaceBody g.name b) g (g.replaceBody g.name b) atCall :=
    { params := rfl
      results := rfl
      resultAttrs := rfl
      refines := fun a a' s s' ha hs entry => TBehaviour.isRefinedBy_trans
        (Act.isRefinedBy_trans htransE) hobs
        (Func.traceRunsFrom_isRefinedBy_of_args lay ρ L hooks hfin hmono (hmono g hg) ha hs
          (oldEntry _ _ _ _ entry)) (h (a', s')) }
  refine ⟨fun x => ?_, fun _ _ _ h => by rwa [Module.declares_replaceBody] at h,
    fun _ _ _ h => by rwa [Module.callable_replaceBody]⟩
  by_cases hx : x = g.name
  · subst hx
    exact .inr ⟨g, _, Module.func?_of_mem hnd hg, Module.func?_replaceBody_self hnd hg b, bb⟩
  · exact .inl (Module.func?_replaceBody_of_ne hx)

end Koan
