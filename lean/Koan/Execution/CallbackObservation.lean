import Koan.Execution.CallbackRecording
import Koan.Execution.TraceSteps

/-!
# Observing complete and diverging callback runs

A public observation groups a callback under its inviting external call. The same projection exists after every finite prefix of a return, undefined behavior, silent divergence or an infinite reacting execution. Expanding it recovers each original phase in order, even while a declaration is suspended.
-/

namespace Koan.CallbackWorld

open Memory CallbackTrace CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

theorem rules_record : letI := tracedOps (d := d) lay ρ items
    Recording (respond (w := unitsOf lay) surface access names) := by
  letI := tracedOps (d := d) lay ρ items
  constructor
  · intro n o args _ _
    exact tracks_ordinary n _
  · intro n o args _
    exact tracks_ordinary n _
  · intro n o good args _
    exact tracks_ordinary n _
  · exact ⟨fun _ _ n => tracks_ordinary n _, fun _ _ _ n => tracks_ordinary n _,
      fun _ _ _ _ n => tracks_ordinary n _⟩
  · intro n mod g ts rs phase
    exact tracks_response n surface access names mod g ts rs phase

/-- At every budget, every relational path has a valid nested public trace.
A return has no suspended invocations left. UB, exhaustion and stuck paths
keep the innermost open callback and its entire event prefix. -/
theorem projects_run (mod : Module d) (hU : mod.Unmarked) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat)
    (s : TraceState N (unitsOf lay)) {out} :
    letI := tracedOps (d := d) lay ρ items
    (f.run (interaction := .ofResponses (respond (w := unitsOf lay) surface access names)) mod args fuel).run s out →
      ∃ obs, CallbackTrace.project out.trace = some obs ∧ obs.flatMap Observation.phases = out.trace := by
  letI := tracedOps (d := d) lay ρ items
  let r := respond (w := unitsOf lay) surface access names
  have h : Tracks 0 (returnedAt 0) (f.run (interaction := .ofResponses r) mod args fuel) := by
    rw [Func.run]
    have rules := rules_record lay names ρ items surface access
    apply Tracks.bindResult (Tracks.callWith rules.hooks fun g env body =>
      runOps_tracks r rules mod hU fuel 0 g env body)
    · rintro ⟨vs,k⟩
      exact Tracks.pure _ rfl
    · intro z; exact Tracks.pure _ trivial
  intro path
  obtain ⟨k,rec,_⟩ := h [] Recorded.empty s out path
  simpa only [List.append_nil,List.reverse_reverse] using rec.project

/-- The order on the internal response phases loses no public observation:
erasing the evaluator's ticks and projecting a completed or partial run
produces the same ordered phases when expanded. -/
theorem projects_marked (mod : Module d) (hU : mod.Unmarked) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat)
    (s : TraceState N (unitsOf lay)) {out} (path : runsFrom lay names ρ items surface access mod f args s fuel out) :
    ∃ obs, CallbackTrace.project (Step.actsOf out.trace) = some obs ∧
      obs.flatMap Observation.phases = Step.actsOf out.trace := by
  letI := tracedOps (d := d) lay ρ items
  letI := markedOps (d := d) lay ρ items
  let run := f.run (interaction := .ofResponses (respond (w := unitsOf lay) surface access names)) mod args fuel
  have eraseEq := erase lay names ρ items surface access mod f args fuel
  have mapped : run.run s (out.mapActs Step.acts) := by
    rw [show run = f.run (interaction := .ofResponses (respond (w := unitsOf lay) surface access names)) mod args fuel from rfl, ← eraseEq]
    exact ⟨out,path,rfl⟩
  have proj := projects_run lay names ρ items surface access mod hU f args fuel s mapped
  rw [TraceEnd.trace_mapActs] at proj
  exact proj

end Koan.CallbackWorld

namespace Koan.CallbackTrace

variable {E A R T O : Type}

def Projects (trace : List (Phase E A R T)) : Prop := ∃ obs, project trace = some obs

theorem Projects.prefix {s t : List (Phase E A R T)} (h : Projects t) (pref : s <+: t) : Projects s := by
  obtain ⟨suffix,rfl⟩ := pref
  obtain ⟨obs,hp⟩ := h
  simp only [project,List.foldlM_append] at hp
  cases hs : s.foldlM Cursor.step ({} : Cursor E A R T) with
  | none => rw [hs] at hp; cases hp
  | some c => exact ⟨c.observe, by simp [project,hs]⟩

def rendered (outcome : Except (String × List (Step (Phase E A R T))) (Except Stuck (Result O) × List (Step (Phase E A R T)))) :
    List (Phase E A R T) :=
  match outcome with
  | .error (_,mt) | .ok (_,mt) => Step.actsOf mt

/-- At every finite point of an infinite reacting execution the public
observer can see all enclosing callbacks, even if an enclosing declaration
never returns. Silent divergence is the projection at its finite bound. -/
theorem projects_before {runs : Nat → TRun (Phase E A R T) O}
    (valid : ∀ n out, runs n out → Projects (rendered out)) {outcome}
    (observed : traceObservable runs outcome) (k : Nat) : Projects (outcome.before k) := by
  cases outcome with
  | ret tr val =>
    obtain ⟨n,mt,h,rfl⟩ := observed
    exact (valid _ _ h).prefix (List.take_prefix ..)
  | ub tr why =>
    obtain ⟨n,mt,h,rfl⟩ := observed
    exact (valid _ _ h).prefix (List.take_prefix ..)
  | diverge tr =>
    obtain ⟨n,runsAt⟩ := observed
    obtain ⟨mt,h,pref,eq⟩ := runsAt n
    have upto := Step.actsOf_prefix (Step.upTo_prefix n mt)
    rw [eq (by omega)] at upto
    exact (valid _ _ h).prefix ((List.take_prefix ..).trans upto)
  | reacts stream =>
    obtain ⟨bound,runsAt⟩ := observed
    obtain ⟨mt,h,correct,more⟩ := runsAt (bound k)
    apply (valid _ _ h).prefix
    have limit : k ≤ (Step.actsOf mt).length :=
      Nat.le_trans (more k (by omega)) (Step.actsOf_prefix (Step.upTo_prefix _ mt)).length_le
    apply List.prefix_iff_getElem?.2
    intro i hi
    have hi' : i<k := by simpa [TOutcome.before] using hi
    have hit := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi' limit)
    have val := correct _ _ hit
    simpa [rendered,TOutcome.before,val] using hit

end Koan.CallbackTrace

namespace Koan.CallbackWorld

open Memory CallbackTrace

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

theorem observed_projects (μ : Nat → N) (mod : Module d) (hU : mod.Unmarked) (f : Func d)
    (args : HVector toType (f.params.map (·.2)))
    {outcome} (actual : traceObservable (observedRuns lay names ρ items surface access μ mod f args) outcome) (k : Nat) :
    ∃ obs, project (outcome.before k) = some obs ∧ obs.flatMap Observation.phases = outcome.before k := by
  have valid : ∀ n out, observedRuns lay names ρ items surface access μ mod f args n out → Projects (rendered out) := by
    rintro n out ⟨raw,path,rfl⟩
    obtain ⟨rep,ok,_⟩ := projects_marked lay names ρ items surface access mod hU f args n _ path
    rcases raw with ⟨why,mt⟩ | ⟨value,mt,after⟩ <;> exact ⟨rep,ok⟩
  obtain ⟨obs,h⟩ := projects_before valid actual k
  exact ⟨obs,h,project_phases _ _ h⟩

end Koan.CallbackWorld
