import Koan.Execution.CallbackFollowBox
import Koan.Execution.CallbackChain

/-!
# The source follows an entry that never returns

A target's call, tail call or callback that enters a function is followed by
the source's entry of the function that the guard selects
(`Conditions.stepEnter`, `Conditions.stepTail`, `Conditions.stepCallback`).
An unchanged function starts a guarded pair of frames (`CCfg.Guard.entryFor`).
A changed one is a black box: the target never leaves it, so the source's
entered frame allows the target's stream (`BlackBoxes.allows_box`), and the
source allows it before the entry (`CCfg.Allows.lift`). A source whose pick
hits UB first allows the target's stream.
-/

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}

/-- A source move, after the source allowed the target's stream from where
the move goes, allows it before the move. -/
theorem allows_of_move [TraceHooksDefault d]
    (hone : letI := markedOps (d := d) lay ρ items
      OneStep (markedResponse (d := d) lay names surface access))
    (hU : src.Unmarked) {c c₁ : CCfg d N (unitsOf lay)} {t t' : List (Step (Acts d))} {F : Nat}
    (hmv : letI := markedOps (d := d) lay ρ items
      CCfg.Move (markedResponse (d := d) lay names surface access) src c c₁ t F)
    (ht : Step.actsOf t ⊑ Step.actsOf t') {T : Nat → Option (Acts d)}
    (h : letI := markedOps (d := d) lay ρ items
      CCfg.Allows (markedResponse (d := d) lay names surface access) src c₁ T) :
    letI := markedOps (d := d) lay ρ items
    CCfg.Allows (markedResponse (d := d) lay names surface access) src c
      (Stream.cat (Step.actsOf t') T) :=
  letI := markedOps (d := d) lay ρ items
  CCfg.Allows.lift hone hU (.single hmv) ht h

/-- A target's call that enters a function, at a guarded pair of frames, is
followed by the source's entry of the function that the guard selects, or
the source allows the target's stream. -/
theorem Conditions.stepEnter [TraceHooksDefault d]
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt)
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    (admit : ∀ ts rs x, src.callable ts rs x = true → tgt.callable ts rs x = true)
    (hone : letI := markedOps (d := d) lay ρ items
      OneStep (markedResponse (d := d) lay names surface access))
    (hU : src.Unmarked)
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)}
    {s s' : TraceState N (unitsOf lay)}
    (hc : CCfg.Guard G gate (.run f env (o :: os) s) (.run f env' (o :: os) s'))
    (hpick : letI := markedOps (d := d) lay ρ items
      callee? o.op = some .picked →
        OpTracePickMonotone (B := Step (Acts d)) (σ := TraceState N (unitsOf lay)) o.op)
    (hreg : o.ownsCoreRegion = false) {args' : HVector toType (sig o.op)}
    (hargs' : env'.operands (sig o.op) o.operands = .ok args') (hT : isTerminator o.op = false)
    {δ : Nat} {sym : Name} {ts : List d.Ty} {vs' : HVector toType ts} {u' : List (Step (Acts d))}
    {before' : TraceState N (unitsOf lay)}
    (sel' : letI := markedOps (d := d) lay ρ items
      Func.TCallsAt tgt o args' s' δ sym ts vs' 0 u' before')
    {g' : Func d} {body' : List (Operation d)} {genv' : Env d}
    (hg' : tgt.func? sym = some g') (hen' : g'.enter vs'.toDVals = .ok (body', genv'))
    {T : Nat → Option (Acts d)} {K : Nat → Nat}
    (hshow : letI := markedOps (d := d) lay ρ items
      TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt
        (.run g' genv' body' { before' with mem := before'.mem.enter })) T K)
    (hcl : Stream.Closed T) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.run f env (o :: os) s) (Stream.cat (Step.actsOf u') T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.run f env (o :: os) s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.run g' genv' body' { before' with mem := before'.mem.enter }) ∧
        Step.actsOf t ⊑ Step.actsOf u' ∧ ∃ sym, src.func? sym = some g' := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  dsimp only
  have matched := hc.run_matched
  obtain ⟨args, hargs, hr⟩ := matched.env.operands hargs'
  obtain ⟨g, hg, rfl⟩ : ∃ g, src.func? sym = some g ∧ rename g = g' := by
    cases h : src.func? sym with
    | none => simp [tables.lookup, h] at hg'
    | some g => simp only [tables.lookup, h, Option.map_some, Option.some.injEq] at hg'; exact ⟨g, rfl, hg'⟩
  rcases sel'.source hr matched.s admit hpick with candidate | ⟨picked, r, u, h, pre⟩
  · obtain ⟨vs, u, before, ⟨sel, hvs, tr, hbefore⟩, accepted⟩ :=
      guards.select hc.run_guarded hargs hargs' hreg hT sel' candidate
    simp only [hg] at accepted
    have hvals := HVector.toDVals_isRefinedBy hvs
    by_cases same : g = rename g
    · rw [← same] at hen'
      obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy hvals hen'
      refine .inr ⟨_, u, _, .enter hreg hargs hT sel hg hen, ?_, Step.actsOf_isRefinedBy tr,
        sym, same ▸ hg⟩
      rw [← same]
      exact CCfg.Guard.entryFor accepted same hvals hbefore hen hen'
    · obtain ⟨body, genv, hen, hal⟩ := BlackBoxes.allows_box lay names ρ items surface access boxes
        ⟨sym, hg⟩ same hvals hbefore (accepted.2 same) hen' hshow hcl
      exact .inl (allows_of_move lay names ρ items surface access hone hU
        (.enter hreg hargs hT sel hg hen) (Step.actsOf_isRefinedBy tr) hal)
  · have hhead : Head response src 0 f env o os s (.error (r, u)) :=
      .call hreg hargs hT picked (.fault picked h)
    exact .inl (CCfg.Allows.ofUB (M := src) (c := CCfg.run f env (o :: os) s)
      ((head_iff (M := src) response (TraceEnd.notStuck_error _ _)).2 hhead)
      (Stream.ShowsRefined.of_prefix (Step.actsOf_isRefinedPrefix pre) T))

/-- A target's callback that enters a function, at a guarded waiting pair,
is followed by the source's callback of the function that the world
invites, or the source allows the target's stream. -/
theorem Conditions.stepCallback [TraceHooksDefault d]
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (mono : surface.Monotone)
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    (hone : letI := markedOps (d := d) lay ρ items
      OneStep (markedResponse (d := d) lay names surface access))
    (hU : src.Unmarked)
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
    {ts : List d.Ty} {phase phase' : CallBoundary d} {s s' : TraceState N (unitsOf lay)}
    (hc : CCfg.Guard G gate (.wait f env o os name ts phase s) (.wait f env' o os name ts phase' s'))
    {g' : Func d} {vs : List (DVal d)} {t' : List (Step (Acts d))} {s₁' : TraceState N (unitsOf lay)}
    {body' : List (Operation d)} {genv' : Env d}
    (hr' : markedResponse (d := d) lay names surface access tgt name ts (returnTypes o.op) phase' s'
      (.ok (.invoke g' vs, t', s₁')))
    (hen' : g'.enter vs = .ok (body', genv'))
    {T : Nat → Option (Acts d)} {K : Nat → Nat}
    (hshow : letI := markedOps (d := d) lay ρ items
      TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt
        (.run g' genv' body' { s₁' with mem := s₁'.mem.enter })) T K)
    (hcl : Stream.Closed T) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.wait f env o os name ts phase s) (Stream.cat (Step.actsOf t') T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.wait f env o os name ts phase s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.run g' genv' body' { s₁' with mem := s₁'.mem.enter }) ∧
        Step.actsOf t ⊑ Step.actsOf t' ∧ ∃ sym, src.func? sym = some g' := by
  letI := markedOps (d := d) lay ρ items
  dsimp only
  have pair := guards.matches_wait lay names ρ items surface access tables mono (CCfg.Guard.wait_gate hc)
  obtain ⟨g, t, s₁, rfl, inv, hr, hit⟩ := pair.invoke hr'
  have invited := guards.invites name ts (returnTypes o.op) g vs s₁ s₁' hit
  have hs₁ : s₁ ⊑ s₁' := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hit; exact h
  by_cases same : g = rename g
  · rw [← same] at hen'
    obtain ⟨sym, hsym⟩ := hit.named
    refine .inr ⟨_, t, _, .callback inv hen', ?_, hr, sym, same ▸ hsym⟩
    rw [← same]
    exact CCfg.Guard.entryFor invited same (refl _) hs₁ hen' hen'
  · obtain ⟨body, genv, hen, hal⟩ := BlackBoxes.allows_box lay names ρ items surface access boxes
      hit.named same (refl _) hs₁ (invited.2 same) hen' hshow hcl
    exact .inl (allows_of_move lay names ρ items surface access hone hU (.callback inv hen) hr hal)

/-- A target's tail call that enters a function, at a guarded pair of
frames, is followed by the source's tail call of the function that the
guard selects, or the source allows the target's stream. -/
theorem Conditions.stepTail [TraceHooksDefault d]
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt)
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    (hone : letI := markedOps (d := d) lay ρ items
      OneStep (markedResponse (d := d) lay names surface access))
    (hU : src.Unmarked)
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)}
    {s s' : TraceState N (unitsOf lay)}
    (hc : CCfg.Guard G gate (.run f env (o :: os) s) (.run f env' (o :: os) s'))
    (hpick : letI := markedOps (d := d) lay ρ items
      callee? o.op = some .picked →
        OpTracePickMonotone (B := Step (Acts d)) (σ := TraceState N (unitsOf lay)) o.op)
    (hreg : o.ownsCoreRegion = false) {args' : HVector toType (sig o.op)}
    (hargs' : env'.operands (sig o.op) o.operands = .ok args') (hT : isTerminator o.op = true)
    (hos : os = []) {δ : Nat} {sym : Name} {ts : List d.Ty} {vs' : HVector toType ts}
    {u' : List (Step (Acts d))} {before' : TraceState N (unitsOf lay)}
    (sel' : letI := markedOps (d := d) lay ρ items
      Func.TTailsAt tgt f o args' s' δ sym ts vs' 0 u' before')
    {g' : Func d} {body' : List (Operation d)} {genv' : Env d}
    (hg' : tgt.func? sym = some g') (hgr' : g'.results = f.results)
    (hen' : g'.enter vs'.toDVals = .ok (body', genv'))
    {T : Nat → Option (Acts d)} {K : Nat → Nat}
    (hshow : letI := markedOps (d := d) lay ρ items
      TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt
        (.run g' genv' body' { before' with mem := before'.mem.exit.enter })) T K)
    (hcl : Stream.Closed T) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.run f env (o :: os) s) (Stream.cat (Step.actsOf u') T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.run f env (o :: os) s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.run g' genv' body' { before' with mem := before'.mem.exit.enter }) ∧
        Step.actsOf t ⊑ Step.actsOf u' ∧ ∃ sym, src.func? sym = some g' := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  dsimp only
  have matched := hc.run_matched
  obtain ⟨args, hargs, hr⟩ := matched.env.operands hargs'
  obtain ⟨g, hg, rfl⟩ : ∃ g, src.func? sym = some g ∧ rename g = g' := by
    cases h : src.func? sym with
    | none => simp [tables.lookup, h] at hg'
    | some g => simp only [tables.lookup, h, Option.map_some, Option.some.injEq] at hg'; exact ⟨g, rfl, hg'⟩
  have hgr : g.results = f.results := (tables.results g).symm.trans hgr'
  rcases sel'.source hr matched.s (Tables.tailCallable access tables _ _ _) hpick with candidate | ⟨picked, r, u, h, pre⟩
  · obtain ⟨vs, u, before, ⟨sel, hvs, tr, hbefore⟩, accepted⟩ :=
      guards.tailSelect hc.run_guarded hargs hargs' hreg hT sel' hg candidate
    have hvals := HVector.toDVals_isRefinedBy hvs
    by_cases same : g = rename g
    · rw [← same] at hen'
      obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy hvals hen'
      refine .inr ⟨_, u, _, .tail hreg hargs hT hos sel hg hgr hen, ?_, Step.actsOf_isRefinedBy tr,
        sym, same ▸ hg⟩
      rw [← same]
      exact CCfg.Guard.tailEntryFor accepted same hvals hbefore hen hen'
    · obtain ⟨body, genv, hen, hal⟩ := BlackBoxes.allows_box lay names ρ items surface access boxes
        ⟨sym, hg⟩ same hvals (TraceState.IsRefinedBy.exit hbefore) (accepted.2 same) hen' hshow hcl
      exact .inl (allows_of_move lay names ρ items surface access hone hU
        (.tail hreg hargs hT hos sel hg hgr hen) (Step.actsOf_isRefinedBy tr) hal)
  · have hhead : Head response src 0 f env o os s (.error (r, u)) :=
      .tailFault hreg hargs hT hos picked h
    exact .inl (CCfg.Allows.ofUB (M := src) (c := CCfg.run f env (o :: os) s)
      ((head_iff (M := src) response (TraceEnd.notStuck_error _ _)).2 hhead)
      (Stream.ShowsRefined.of_prefix (Step.actsOf_isRefinedPrefix pre) T))

end Koan.CallbackWorld
