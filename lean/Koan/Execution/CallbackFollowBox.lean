import Koan.Execution.CallbackFollowWorld
import Koan.Execution.CallbackCompleted
import Koan.Execution.TraceShowsObs

/-!
# A changed function that the target enters and never leaves

A branch that enters a function, by a call, a tail call or a callback, never
comes back to the caller: a call that returns is one `ret` move. So when the
entered function is a changed one, the target's callee shows the target's
stream at every budget, and its body's runs diverge
(`TShows.toObservable`). The black box (`BlackBoxes`) gives the source's
callee UB, or a divergence whose stream the target's refines, and the
source's entered frame allows the target's stream
(`BlackBoxes.allows_box`). The paths of an entered frame that run out of
fuel are those of its entry (`CCfg.exh_iff_enter`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d}

/-- The paths of an entered frame that run out of fuel are those of the
function's entry. -/
theorem CCfg.exh_iff_enter [HooksDefault d (TraceM (Step A) (TraceState N w))] {g : Func d}
    {vs : List (DVal d)} {body : List (Operation d)} {genv : Env d} {s : TraceState N w}
    (hen : g.enter vs = .ok (body, genv)) (n : Nat) (mt : List (Step A)) :
    CCfg.exh respond M (.run g genv body { s with mem := s.mem.enter }) n mt ↔
      ∃ s₂, (enter respond M n g vs).run s (.ok (.ok .fuelExhausted, mt, s₂)) := by
  constructor
  · rintro ⟨s₁, h⟩
    exact ⟨_, (enter_iff respond (TraceEnd.notStuck_ok _ _ _)).2 ⟨body, genv, _, hen, h, rfl⟩⟩
  · rintro ⟨s₂, h⟩
    obtain ⟨body', genv', e, hen', he, heq⟩ := (enter_iff respond (TraceEnd.notStuck_ok _ _ _)).1 h
    rw [hen] at hen'
    cases hen'
    rcases e with ⟨_, _⟩ | ⟨y, t₁, s₁⟩
    · cases heq
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, -⟩ := heq
    exact ⟨s₁, he⟩

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}

/-- A changed function that the target enters and that shows a closed
stream at every budget is entered by the source too, and the source's
entered frame allows the stream. -/
theorem BlackBoxes.allows_box [TraceHooksDefault d]
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    {g : Func d} (hg : ∃ sym, src.func? sym = some g) (hne : g ≠ rename g)
    {vs vs' : List (DVal d)} {s t : TraceState N (unitsOf lay)} (hvs : vs ⊑ vs') (hs : s ⊑ t)
    (hat : atCall g vs s vs' t) {body' : List (Operation d)} {genv' : Env d}
    (hen' : (rename g).enter vs' = .ok (body', genv'))
    {T : Nat → Option (Acts d)} {K : Nat → Nat}
    (hshow : letI := markedOps (d := d) lay ρ items
      TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt
        (.run (rename g) genv' body' { t with mem := t.mem.enter })) T K)
    (hcl : Stream.Closed T) :
    letI := markedOps (d := d) lay ρ items
    ∃ body genv, g.enter vs = .ok (body, genv) ∧
      CCfg.Allows (markedResponse (d := d) lay names surface access) src
        (.run g genv body { s with mem := s.mem.enter }) T := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  have hshow' : TShows (TRun.exh (fromBody (fun k =>
      (enterBody lay names ρ items surface access tgt k (rename g) vs').run t))) T K :=
    hshow.congr fun n mt => by
      rw [CCfg.exh_iff_enter hen']
      rfl
  obtain ⟨t₁, ht₁, hdiv, hact⟩ := hshow'.toObservable hcl
  obtain ⟨to, hto, hle⟩ := boxes g hg hne vs s vs' t hvs hs hat t₁ ht₁
  match to, hto, hle with
  | .ub tr r, ⟨n, mt, hn, htr⟩, hle =>
    obtain ⟨body, genv, e, hen, he, heq⟩ :=
      (enter_iff response (TraceEnd.notStuck_error _ _)).1 (show (enter response src n g vs).run s _ from hn)
    rcases e with ⟨r', mt'⟩ | ⟨_, _, _⟩
    · simp only [Except.map, Except.error.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨body, genv, hen, CCfg.Allows.ofUB (n := n) (r := r) (mt := mt) he fun i a ha => ?_⟩
      obtain ⟨b, hb, hab⟩ := hle i a (htr ▸ ha)
      exact ⟨b, hact i ▸ hb, hab⟩
    · cases heq
  | .ret _ _, _, hle =>
    match t₁, hdiv with
    | .diverge _, _ | .reacts _, _ => exact (hle : False).elim
  | .diverge tr₀, hto, hle | .reacts T₀, hto, hle =>
    obtain ⟨K₀, hK⟩ := TShows.ofObservable hto trivial
    obtain ⟨mt₀, hmt₀, -⟩ := hK 0
    obtain ⟨s₂, hmt₀⟩ := hmt₀
    obtain ⟨body, genv, e, hen, -, -⟩ :=
      (enter_iff response (TraceEnd.notStuck_ok _ _ _)).1 (show (enter response src 0 g vs).run s _ from hmt₀)
    refine ⟨body, genv, hen, .inr ⟨_, K₀, hK.congr fun n mt => ?_, fun i => ?_⟩⟩
    · rw [CCfg.exh_iff_enter hen]
      rfl
    · rw [← hact i]
      exact TOutcome.stream_isRefinedBy (by exact trivial) hdiv hle i

end Koan.CallbackWorld
