import Koan.Execution.CallbackExchanges

/-!
# Partial exchange paths to a later phase

A waiting declaration answers its world response by response. `Completed`
describes a whole exchange, which always ends at a response's `ret`, so it
cannot describe a pair that waits in the middle of an exchange. The
whole-branch proof needs exactly that: the path from the request through a
callback body and its resume to the pair's current phase, which `finish`
must replay to build the call's `Next.returned`.

`PathToPhase` is that partial path: the phase and traced state it starts
at, the responses and callback bodies the target has run, the trace they
showed, and the phase, traced state and budget it stops at. A callback's
response and body and the resume of `CCfg.Move.back` compose one `resume`
step; the request's phase is `refl`. `append` follows one path by another
from its endpoint at the budget it stops at. At a phase the world finishes,
the path and the finish response are a completed exchange, whose run is the
target's whole dispatch from the request (`PathToPhase.completed`).
-/

namespace Koan.CallInteraction

variable {B σ : Type} {d : Dialect} [TyDenote d.Ty]

/-- A partial exchange from a waiting declaration to a later phase: the
responses and callback bodies the target has run, the trace they showed,
and the phase, state and budget it stops at. -/
inductive PathToPhase (respond : CallBoundary d → TraceM B σ (CallResponse d))
    (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM B σ)) :
    Nat → CallBoundary d → σ → List B → Nat → CallBoundary d → σ → Prop where
  | refl (n : Nat) (phase : CallBoundary d) (s : σ) :
      PathToPhase respond enter n phase s [] n phase s
  | resume {n : Nat} {phase : CallBoundary d} {s : σ} {target : Func d}
      {args : List (DVal d)} {t : List B} {before : σ} {vs : List (DVal d)} {k : Nat}
      {u : List B} {after : σ} {t_rest : List B} {stop : Nat}
      {phase' : CallBoundary d} {s' : σ} :
      respond phase s (.ok (.invoke target args, t, before)) →
      (enter (n + 1) target args).run before (.ok (.ok (.ret (vs, k)), u, after)) →
      PathToPhase respond enter (min k n) (.returned vs) after t_rest stop phase' s' →
      PathToPhase respond enter (n + 1) phase s (t ++ (u ++ t_rest)) stop phase' s'

variable (respond : CallBoundary d → TraceM B σ (CallResponse d))
  (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM B σ))

/-- A path that ends at a phase the world finishes is a completed exchange:
the target's whole dispatch from the request returns, with the path's trace
followed by the finish response's. -/
theorem PathToPhase.completed {n m : Nat} {phase : CallBoundary d} {s : σ}
    {trace : List B} {phase' : CallBoundary d} {s' : σ} {vs : List (DVal d)}
    {t : List B} {after : σ}
    (path : PathToPhase respond enter n phase s trace m phase' s')
    (hfin : respond phase' s' (.ok (.finish vs, t, after))) :
    ∃ left : Nat,
      Completed respond enter phase s n (.ok (.ok (.ret (vs, left)), trace ++ t, after)) := by
  induction path with
  | refl n phase s =>
    exact ⟨n, .finish hfin⟩
  | @resume n phase s target args t₀ before vs₀ k u after₀ t_rest stop phase' s'
      hresp hrun rest ih =>
    obtain ⟨left, hsub⟩ := ih hfin
    refine ⟨left, ?_⟩
    have hrun' : (AtExchange respond enter (min k n) (.returned vs₀)).run after₀
        (.ok (.ok (.ret (vs, left)), t_rest ++ t, after)) :=
      (completed_iff respond enter (n := min k n) (phase := .returned vs₀) (s := after₀)
        (out := (Except.ok (Except.ok (Result.ret (vs, left)), t_rest ++ t, after) : CompletedEnd d B σ))
        (by trivial)).2 hsub
    have hcomp := Completed.resume (respond := respond) (enter := enter) hresp hrun hrun'
    simpa [TraceEnd.after, List.append_assoc] using hcomp

/-- A path can be followed by a path from its endpoint at the budget it
stops at; the result keeps the first path's start and the second's stop. -/
theorem PathToPhase.append {n m : Nat} {phase : CallBoundary d} {s : σ}
    {trace : List B} {mid : CallBoundary d} {sm : σ}
    (p : PathToPhase respond enter n phase s trace m mid sm)
    {stop : Nat} {stopPhase : CallBoundary d} {se : σ} {trace' : List B}
    (q : PathToPhase respond enter m mid sm trace' stop stopPhase se) :
    PathToPhase respond enter n phase s (trace ++ trace') stop stopPhase se := by
  induction p with
  | refl k phase s => simpa using q
  | @resume k phase s target args t before vs j u after t_rest m mid sm hresp hrun rest ih =>
    simpa only [List.append_assoc] using
      (PathToPhase.resume (respond := respond) (enter := enter) hresp hrun (ih q))

end Koan.CallInteraction
