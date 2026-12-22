import Koan.Execution.CallbackFollowAllows
import Koan.Execution.CallbackFinite

/-!
# Divergence through callbacks refines

A target whose entry diverges, silently or with acts forever, shows its
outcome's stream at every budget (`TShows.ofObservable`). The source's entry,
which the guard pairs with the target's, allows that stream
(`Setting.allows`): it hits UB after acts that the stream first shows,
refined, or shows at every budget a stream that the target's refines, and
then diverges with that stream (`TShows.toObservable`). Either outcome refines
the target's (`Setting.diverges_refines`).

`Setting.ofConditions` gathers the `Setting` from `completed_refines`'s
assumptions, the finiteness of the ops' outcomes, and the world's recorded
answer determining its choice (`CallbackWorld.finite_rules`). The callee
bodies' contract is `program_allowed`'s for unchanged functions and the black
box for changed ones.
-/

namespace Koan

variable {A : Type} [HRefinement A A]

/-- A stream that a closed stream refines is closed. -/
theorem Stream.Closed.of_isRefinedBy {S T : Nat → Option A} (h : Stream.IsRefinedBy S T)
    (hT : Stream.Closed T) : Stream.Closed S := fun i hi => by
  have h₁ : (T (i + 1)).isSome := by
    cases hS : S (i + 1) with
    | none => rw [hS] at hi; cases hi
    | some a => cases hT' : T (i + 1) with
      | none => exact absurd ((h (i + 1)).1.2 hT') (by rw [hS]; exact Option.some_ne_none a)
      | some b => rfl
  cases hS : S i with
  | some a => rfl
  | none => exact absurd ((h i).1.1 hS) (Option.isSome_iff_ne_none.1 (hT i h₁))

end Koan

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}

/-- `completed_refines`'s assumptions, with the finiteness of the ops'
outcomes and the world's recorded answer determining its choice, give the
`Setting` of the divergence proof, for the functions that the source can call
and the entry `f`. -/
theorem Setting.ofConditions [TraceHooksDefault d]
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (decs : ∀ sym ts rs, src.declares sym ts rs = tgt.declares sym ts rs)
    (admit : ∀ ts rs sym, src.callable ts rs sym = true → tgt.callable ts rs sym = true)
    (unmarked : src.Unmarked) (unmarkedTgt : tgt.Unmarked)
    (mono : surface.Monotone) (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    {f : Func d} (ordinary : ∀ g, g = f ∨ (∃ sym, src.func? sym = some g) →
      ∀ block ∈ g.blocks, Ordinary lay ρ items block.body)
    (encode : ∀ a b, surface.answer a = surface.answer b → a = b)
    (hops : letI := DialectTrace.traceAt (d := d) lay ρ items
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay))) :
    Setting lay names ρ items surface access G atCall gate src tgt rename
      (fun g => g = f ∨ ∃ sym, src.func? sym = some g) where
  guards := guards
  tables := tables
  decs := decs
  admit := admit
  unmarked := unmarked
  unmarkedTgt := unmarkedTgt
  mono := mono
  refl := refl
  boxes := boxes
  called sym _ h := .inr ⟨sym, h⟩
  ordinary := ordinary
  bodies := by
    letI := markedOps (d := d) lay ρ items
    intro g args a args' b found values memory entry k out run
    by_cases same : g = rename g
    · rw [← same] at run
      apply entry_allowed (markedResponse (d := d) lay names surface access) values memory
        (entry.1 same) _ run
      intro body initial initial' hen hen' hr hs hG e he
      obtain ⟨sym, hg⟩ := found
      obtain ⟨block, member, _, _, bodyEq⟩ := Func.enter_eq_ok hen'
      cases bodyEq
      exact program_allowed lay names ρ items surface access guards tables decs admit unmarked
        unmarkedTgt mono refl boxes (fun g => g = f ∨ ∃ sym, src.func? sym = some g)
        (fun sym _ h => .inr ⟨sym, h⟩) ordinary k g (.inr ⟨sym, hg⟩) block.body
        (ordinary g (.inr ⟨sym, hg⟩) _ (List.mem_of_mem_head? member)) _ _ _ _ hr hs hG e he
    · exact fromBody_allowed (boxes g found same args a args' b values memory (entry.2 same)) run
  hone := marked_oneStep lay names ρ items surface access
  hfin := finite_rules lay names ρ items surface access TraceHooksFinite.of_default encode hops

variable {lay names ρ items surface access} {eligible : Func d → Prop}

/-- Every diverging outcome of a target's entry is refined by an outcome of
the source's entry, which the guard pairs with it. -/
theorem Setting.diverges_refines [TraceHooksDefault d]
    (hs : Setting lay names ρ items surface access G atCall gate src tgt rename eligible)
    {f : Func d} (helig : eligible f) {vals vals' : List (DVal d)} {s t : TraceState N (unitsOf lay)}
    (values : vals ⊑ vals') (states : s ⊑ t) (entry : Entry G f vals s vals' t)
    {out : TOutcome (Acts d) (List (DVal d) × TraceState N (unitsOf lay))} (hdiv : out.Diverges)
    (path : traceObservable (fromEntry lay names ρ items surface access tgt f vals' t) out) :
    ∃ before, traceObservable (fromEntry lay names ρ items surface access src f vals s) before ∧
      before ⊑ out := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  obtain ⟨K, hK⟩ := TShows.ofObservable path hdiv
  obtain ⟨mt₀, ⟨s₂, hmt₀⟩, -⟩ := hK 0
  obtain ⟨body, genv', -, hen', -, -⟩ :=
    (enter_iff response (TraceEnd.notStuck_ok _ _ _)).1 (show (enter response tgt 0 f vals').run t _ from hmt₀)
  obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy values hen'
  have hshow : TShows (CCfg.exh response tgt (.run f genv' body { t with mem := t.mem.enter }))
      out.act? K := hK.congr fun n mt => by
    rw [CCfg.exh_iff_enter hen']
    rfl
  have hguard : CCfg.Guard G gate (.run f genv body { s with mem := s.mem.enter })
      (.run f genv' body { t with mem := t.mem.enter }) := CCfg.Guard.entry entry values states hen hen'
  have hx : Framed lay ρ items eligible (.run f genv body { s with mem := s.mem.enter }) := by
    rintro f₀ env₀ os₀ s₀ h
    cases h
    obtain ⟨e, he, -, -, hp⟩ := Func.enter_eq_ok hen
    cases hp
    exact ⟨helig, hs.ordinary f helig e (List.mem_of_head? he)⟩
  have hcl := TOutcome.act?_closed hdiv
  rcases hs.allows hguard hx hcl hshow with ⟨n, r, mt, hu, hsr⟩ | ⟨S, K', hS, hr⟩
  · refine ⟨.ub (Step.actsOf mt) r, ⟨n, mt, ?_, rfl⟩, hsr⟩
    exact (enter_iff response (TraceEnd.notStuck_error _ _)).2 ⟨body, genv, _, hen, hu, rfl⟩
  · have hS' : TShows (TRun.exh (fromEntry lay names ρ items surface access src f vals s)) S K' :=
      hS.congr fun n mt => by
        rw [CCfg.exh_iff_enter hen]
        rfl
    obtain ⟨t₀, ht₀, hdiv₀, hact⟩ := hS'.toObservable (Stream.Closed.of_isRefinedBy hr hcl)
    refine ⟨t₀, ht₀, TOutcome.isRefinedBy_of_stream hdiv₀ hdiv ?_⟩
    have e : t₀.act? = S := funext hact
    rw [e]
    exact hr

end Koan.CallbackWorld
