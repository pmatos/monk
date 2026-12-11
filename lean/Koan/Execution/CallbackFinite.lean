import Koan.Execution.ExternalCallPlaces
import Koan.Execution.Callback
import Koan.Execution.TraceFiniteRuns
import Koan.Execution.CallbackRuns
import Koan.Execution.CallbackHooks
import Koan.Execution.TraceKonig
import Koan.Execution.CallbackRefine

/-!
# Finitely many callback outcomes at a fixed world

A fixed sequence of world choices determines each declaration response. At a fixed budget there are finitely many matching exhausted traces whenever every ordinary instruction and target selection has finitely many outcomes. Callback bodies use the same fuel as their callers, including bodies entered recursively through later declarations.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] {E A N : Type} {u : N → Nat}

abbrev Marked (E A N : Type) (u : N → Nat) := TraceM (Step (Act E A)) (TraceState N u)

/-- Returning or calling the actual body chosen by the world preserves
finiteness under a fixed stream of world responses. -/
theorem exchange_finite (respond : CallBoundary d → Marked E A N u (CallResponse d))
    (hr : ∀ phase, StepFinitelyMany (respond phase)) (bound : Nat)
    (enter : (k : Nat) → k ≤ bound → Func d → List (DVal d) → BodyResult d (Marked E A N u))
    (he : ∀ n h f vs, ExceptStepFinite (enter n h f vs)) :
    ∀ n h phase, ExceptStepFinite (exchange respond bound enter n h phase) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h phase
    rw [exchange]
    apply ExceptStepFinite.bind (ExceptStepFinite.lift (hr phase))
    intro answer
    cases answer with
    | finish vs => exact ExceptStepFinite.pure _
    | invoke f vs =>
      apply ExceptStepFinite.bind (he _ _ _ _)
      rintro (⟨vs,k⟩|_)
      · cases n with
        | zero => exact ExceptStepFinite.pure _
        | succ prev => exact ih (min k prev) (by omega) _ _
      · exact ExceptStepFinite.pure _

variable [DecidableEq N] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [den : DialectDenote d (Marked E A N u)]

/-- Ordinary instructions have finite choices under the world's fixed
responses. Calls use the same property at each of their response phases. -/
structure Finite (respond : Respond d (Marked E A N u)) : Prop where
  denote : ∀ o args, isTerminator o = false → callee? o = none → StepFinitelyMany (den.denote o args)
  exit : ∀ o args, isTerminator o = true → callee? o = none → StepFinitelyMany (den.exit o args)
  pick : ∀ o good args, callee? o = some .picked → StepFinitelyMany (den.pick o good args)
  hooks : HooksStepFinite d E A (TraceState N u)
  response : ∀ mod g ts rs phase, StepFinitelyMany (respond mod g ts rs phase)

theorem runOps_finite (respond : Respond d (Marked E A N u)) (rules : Finite respond) (mod : Module d)
    (hU : mod.Unmarked) (fuel : Nat) :
    ∀ f env os, ExceptStepFinite (Func.runOps (protocol := .ofResponses respond) mod fuel f env os) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f env os
    match fuel, os with
    | 0, _ => simp only [Func.runOps]; exact ExceptStepFinite.pure _
    | _ + 1, [] => simp only [Func.runOps]; exact ExceptStepFinite.liftExcept _
    | n + 1, o :: os =>
      simp only [Func.runOps, ofResponses,
        CallInteraction.interactCall_unmarked (m := Marked E A N u) hU]
      all_goals repeat' first
        | apply ExceptStepFinite.pure
        | apply ExceptStepFinite.liftExcept
        | (apply ExceptStepFinite.callWith rules.hooks; intro _ _ _)
        | (apply ExceptStepFinite.tailBody rules.hooks; intro _ _ _)
        | apply ExceptStepFinite.bind; rotate_left; intro _
        | apply ExceptStepFinite.lift
        | apply rules.denote <;> first | assumption | simpa using ‹¬isTerminator o.op = true›
        | apply rules.exit <;> assumption
        | apply rules.pick <;> assumption
        | apply exchange_finite _ (rules.response _ _ _ _); intro _ _ _ _
        | exact ih _ (by omega) _ _ _
        | split

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DialectEffects d] [DialectTrace d]
  {N σ α : Type}

/-- Turning ordinary answers into one side of the response type keeps a
finite fixed-answer choice set. Any world word requesting a callback has
no matching ordinary answer at its position. -/
theorem finite_inject {x : TraceM (DialectTrace.Acts d) σ α} (h : TraceFinitelyMany x) :
    TraceFinitelyMany (TraceM.mapActs inject x) := by
  intro state stream
  let plain (i : Nat) := (stream i).bind Sum.getLeft?
  obtain ⟨L, cover⟩ := h state plain
  refine ⟨L.map fun p => (p.1, p.2.1.flatMap inject, p.2.2), ?_⟩
  intro value trace final path agrees
  obtain ⟨out, hp, he⟩ := path
  rcases out with ⟨why,t⟩|⟨a,t,s⟩
  · cases he
  · simp only [TraceEnd.mapActs, Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    apply List.mem_map.2
    refine ⟨_,cover _ _ _ hp ?_,rfl⟩
    intro i act atIndex
    let lifted : Acts d := ⟨.inl act.event,.inl act.answer⟩
    have hpos : (t.flatMap inject)[i]? = some lifted := by
      change (t.flatMap (fun x => [(⟨.inl x.event,.inl x.answer⟩ : Acts d)]))[i]? = some lifted
      rw [← List.map_eq_flatMap, List.getElem?_map, atIndex]
      rfl
    simp [plain, agrees i lifted hpos, lifted]

variable {E A : Type}

theorem finite_mark (tick : Bool) {x : TraceM (Act E A) σ α} (h : TraceFinitelyMany x) :
    StepFinitelyMany (mark tick x) := by
  cases tick with
  | true => exact h.step
  | false =>
    intro s stream
    obtain ⟨L, cover⟩ := h s stream
    refine ⟨L.map fun p => (p.1, p.2.1.flatMap (fun a => [Step.act a]), p.2.2), ?_⟩
    intro v mt after run agrees
    obtain ⟨(_|⟨v',t,s'⟩), hr, he⟩ := run
    · cases he
    · simp only [TraceEnd.mapActs, Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      apply List.mem_map.2
      refine ⟨_,cover _ _ _ hr ?_,rfl⟩
      exact (Step.actsOf_flatMap_act t) ▸ agrees

variable [DecidableEq N] [DecidableEq d.Ty] [DialectCall d] [DialectValidation d] [TyRefinement d.Ty] [TyPointers d.Ty]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

theorem finite_rules [TraceHooksDefault d] (encode : ∀ a b, surface.answer a = surface.answer b → a=b)
    (hops : letI := DialectTrace.traceAt (d := d) lay ρ items
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay))) :
    letI := markedOps (d := d) lay ρ items
    CallInteraction.Finite (markedResponse lay names surface access) := by
  letI := markedOps (d := d) lay ρ items
  letI := DialectTrace.traceAt (d := d) lay ρ items
  constructor
  · intro o args ht hc
    exact finite_mark true (finite_inject ((hops.1 o hc args).1 ht))
  · intro o args ht hc
    exact finite_mark true (finite_inject ((hops.1 o hc args).2 ht))
  · intro o good args hp
    exact finite_mark true (finite_inject (hops.2.2 o hp good args))
  · exact .of_default ExceptStepFinite.bindRelation inferInstance inferInstance
  · intro mod name ts rs phase
    exact finite_mark _ (respond_finite surface access names encode mod name ts rs phase)

end Koan.CallbackWorld

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {E A N : Type} {w : N → Nat} [DecidableEq N] [DialectDenote d (Marked E A N w)]

theorem run_finite (respond : Respond d (Marked E A N w)) (finite : Finite respond)
    (mod : Module d) (hU : mod.Unmarked) (f : Func d) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    ExceptStepFinite (f.run (interaction := .ofResponses respond) mod args fuel) := by
  simp only [Func.run]
  apply ExceptStepFinite.bind
    (ExceptStepFinite.callWith finite.hooks fun g env body =>
      runOps_finite respond finite mod hU fuel g env body)
  rintro (⟨vs,k⟩|_) <;> exact ExceptStepFinite.pure _

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

/-- Finitely many exhausted marked traces are possible at any one budget
under the world's fixed answers, including its requests for callbacks. -/
theorem observedRuns_finite (μ : Nat → N) (mod : Module d) (hU : mod.Unmarked) (f : Func d)
    (args : HVector toType (f.params.map (·.2)))
    (finite : letI := markedOps (d := d) lay ρ items
      CallInteraction.Finite (markedResponse (d := d) lay names surface access)) :
    TRun.FinitelyMany (observedRuns lay names ρ items surface access μ mod f args) := by
  letI := markedOps (d := d) lay ρ items
  intro n answers
  obtain ⟨C, cover⟩ := CallInteraction.run_finite _ finite mod hU f args n
    (TraceState.init (RunItems.start d lay ρ items)) answers
  refine ⟨C.map (·.2.1), ?_⟩
  rintro mt ⟨out,h,he⟩ agrees
  rcases out with ⟨why,t⟩ | ⟨value,t,final⟩
  · cases he
  rcases value with er | (vs | _)
  · cases he
  · cases he
  · cases he
    exact List.mem_map.2 ⟨_,cover _ _ _ h agrees,rfl⟩

end Koan.CallbackWorld
