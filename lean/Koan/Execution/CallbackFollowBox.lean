import Koan.Execution.CallbackFollowWorld
import Koan.Execution.CallbackCompleted
import Koan.Execution.CallbackCallSteps
import Koan.Execution.TraceShowsObs

/-!
# A changed function that the target enters and never leaves

A branch that enters a function, by a call, a tail call or a callback, never
comes back to the caller: a call that returns is one `ret` move. So when the
entered function is a changed one, the target's dispatch shows the target's
stream at every budget, and its runs diverge (`TShows.toObservable`). The
black box (`BlackBoxes`) gives the source's dispatch UB, or a divergence
whose stream the target's refines (`BlackBoxes.allows_call`). A black box
speaks of whole dispatches, whichever of the call's entries they take (#53),
so the source follows the dispatch into it, not one entered frame
(`CCfg.Calls.allows`).

A tail call's callee is a dispatch only with the default hooks at its
places (#293). With them, the paths of an entered frame that run out of fuel are those of its
dispatch (`CCfg.exh_iff_enter`), and the source's entered frame allows the
target's stream (`BlackBoxes.allows_box`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d}

/-- With the default hooks at a function's places, the paths of an entered
frame that run out of fuel are those of the function's entry. -/
theorem CCfg.exh_iff_enter {g : Func d} (hg : g.HooksDefaultAt (TraceM (Step A) (TraceState N w)))
    {vs : List (DVal d)} {body : List (Operation d)} {genv : Env d} {s : TraceState N w}
    (hen : g.enter vs = .ok (body, genv)) (n : Nat) (mt : List (Step A)) :
    CCfg.exh respond M (.run g genv body { s with mem := s.mem.enter }) n mt ↔
      ∃ s₂, (enter respond M n g vs).run s (.ok (.ok .fuelExhausted, mt, s₂)) := by
  constructor
  · rintro ⟨s₁, h⟩
    exact ⟨_, (enter_iff_default respond hg (TraceEnd.notStuck_ok _ _ _)).2 ⟨body, genv, _, hen, h, rfl⟩⟩
  · rintro ⟨s₂, h⟩
    obtain ⟨body', genv', e, hen', he, heq⟩ := (enter_iff_default respond hg (TraceEnd.notStuck_ok _ _ _)).1 h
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

/-- A changed function whose dispatch in the target, on arguments and from
a traced state that refine the source's at its entry condition, shows a
closed stream at every budget: the source's dispatch hits UB after acts
that the stream first shows, refined, or shows at every budget a stream
that the target's refines. -/
theorem BlackBoxes.allows_call
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    {g : Func d} (hg : ∃ sym, src.func? sym = some g) (hne : g ≠ rename g)
    {vs vs' : List (DVal d)} {s t : TraceState N (unitsOf lay)} (hvs : vs ⊑ vs') (hs : s ⊑ t)
    (hat : atCall g vs s vs' t) {T : Nat → Option (Acts d)} {K : Nat → Nat}
    (hshow : letI := markedOps (d := d) lay ρ items
      TShows (enterExh (markedResponse (d := d) lay names surface access) tgt (rename g) vs' t) T K)
    (hcl : Stream.Closed T) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    (∃ n r mt, (enter response src n g vs).run s (.error (r, mt)) ∧
        Stream.ShowsRefined (Step.actsOf mt) T) ∨
      ∃ S K, TShows (enterExh response src g vs s) S K ∧ Stream.IsRefinedBy S T := by
  letI := markedOps (d := d) lay ρ items
  have hshow' : TShows (TRun.exh (fromBody (fun k =>
      (enterBody lay names ρ items surface access tgt k (rename g) vs').run t))) T K :=
    hshow.congr fun _ _ => Iff.rfl
  obtain ⟨t₁, ht₁, hdiv, hact⟩ := hshow'.toObservable hcl
  obtain ⟨to, hto, hle⟩ := boxes g hg hne vs s vs' t hvs hs hat t₁ ht₁
  match to, hto, hle with
  | .ub tr r, ⟨n, mt, hn, htr⟩, hle =>
    refine .inl ⟨n, r, mt, hn, fun i a ha => ?_⟩
    obtain ⟨b, hb, hab⟩ := hle i a (htr ▸ ha)
    exact ⟨b, hact i ▸ hb, hab⟩
  | .ret _ _, _, hle =>
    match t₁, hdiv with
    | .diverge _, _ | .reacts _, _ => exact (hle : False).elim
  | .diverge tr₀, hto, hle | .reacts T₀, hto, hle =>
    obtain ⟨K₀, hK⟩ := TShows.ofObservable hto trivial
    refine .inr ⟨_, K₀, hK.congr fun _ _ => Iff.rfl, fun i => ?_⟩
    rw [← hact i]
    exact TOutcome.stream_isRefinedBy (by exact trivial) hdiv hle i

/-- With the default hooks at the places of a changed function in both
modules, a changed function that the target enters and that shows a closed
stream at every budget is entered by the source too, and the source's
entered frame allows the stream. -/
theorem BlackBoxes.allows_box
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    {g : Func d} (hg : ∃ sym, src.func? sym = some g) (hne : g ≠ rename g)
    (hd : letI := markedOps (d := d) lay ρ items
      g.HooksDefaultAt (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))))
    (hd' : letI := markedOps (d := d) lay ρ items
      (rename g).HooksDefaultAt (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))))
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
  rcases boxes.allows_call lay names ρ items surface access hg hne hvs hs hat
      (hshow.congr fun n mt => CCfg.exh_iff_enter hd' hen' n mt) hcl with
    ⟨n, r, mt, hn, hsr⟩ | ⟨S, K₀, hK, hr⟩
  · obtain ⟨body, genv, e, hen, he, heq⟩ :=
      (enter_iff_default response hd (TraceEnd.notStuck_error _ _)).1 hn
    rcases e with ⟨r', mt'⟩ | ⟨_, _, _⟩
    · simp only [Except.map, Except.error.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨body, genv, hen, CCfg.Allows.ofUB (n := n) he hsr⟩
    · cases heq
  · obtain ⟨mt₀, ⟨s₂, hmt₀⟩, -⟩ := hK 0
    obtain ⟨body, genv, e, hen, -, -⟩ :=
      (enter_iff_default response hd (TraceEnd.notStuck_ok _ _ _)).1 hmt₀
    exact ⟨body, genv, hen, .inr ⟨S, K₀, hK.congr fun n mt => (CCfg.exh_iff_enter hd hen n mt).symm, hr⟩⟩

end Koan.CallbackWorld
