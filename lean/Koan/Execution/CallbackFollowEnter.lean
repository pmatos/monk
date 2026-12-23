import Koan.Execution.CallbackFollowBox
import Koan.Execution.CallbackChain

/-!
# The source follows an entry that never returns

A target's call, tail call or callback that enters a function is followed by
the source's entry of the function that the guard selects
(`Conditions.stepEnter`, `Conditions.stepTail`, `Conditions.stepCallback`).
An unchanged function's entry is allowed by the source's (#53): by UB of
the source's call, or by an entry whose acts, traced state and environment
the target's refine, which starts a guarded pair of frames
(`Func.TEnters.allowedBody`, `CCfg.Guard.entry`). A changed one is a black
box: the target never leaves it, so the source's dispatch allows the
target's stream (`BlackBoxes.allows_call`), and the source allows it before
the call (`CCfg.Calls.allows`). A tail call's black box needs the default
at the places of both modules' functions (#293), with which the source's entered frame allows the stream
(`BlackBoxes.allows_box`) and the source allows it before the entry
(`CCfg.Allows.lift`). A source whose pick hits UB first allows the target's
stream.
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
theorem allows_of_move (hooks : CallbackHooksLaws lay ρ items)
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
  CCfg.Allows.lift hooks.silent hone hU (.single hmv) ht h

/-- A target's call that enters a function, at a guarded pair of frames, is
followed by the source's entry of the function that the guard selects, or
the source allows the target's stream. -/
theorem Conditions.stepEnter (hooks : CallbackHooksLaws lay ρ items)
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt)
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    (admit : ∀ ts rs x, src.callable ts rs x = true → tgt.callable ts rs x = true)
    (hone : letI := markedOps (d := d) lay ρ items
      OneStep (markedResponse (d := d) lay names surface access))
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
    {t₁' : List (Step (Acts d))} {s₂' : TraceState N (unitsOf lay)} {env₁' : Env d}
    (hE' : letI := markedOps (d := d) lay ρ items
      Func.TEnters (Step (Acts d)) g' vs'.toDVals before' t₁' s₂' env₁')
    {T : Nat → Option (Acts d)} {K : Nat → Nat}
    (hshow : letI := markedOps (d := d) lay ρ items
      TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt
        (.run g' env₁' body' s₂')) T K)
    (hcl : Stream.Closed T) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.run f env (o :: os) s) (Stream.cat (Step.actsOf (u' ++ t₁')) T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.run f env (o :: os) s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.run g' env₁' body' s₂') ∧
        Step.actsOf t ⊑ Step.actsOf (u' ++ t₁') ∧ ∃ sym, src.func? sym = some g' := by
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
    have hcalls : CCfg.Calls response src (.run f env (o :: os) s) δ u before g vs.toDVals :=
      .call hreg hargs hT sel hg
    by_cases same : g = rename g
    · rw [← same] at hen' hE' ⊢
      obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy hvals hen'
      rcases Func.TEnters.allowedBody hooks.monotone hvals hbefore hE' with
        ⟨r, t₁, hub, hpre⟩ | ⟨t₁, s₂, env₁, hE, ht₁, hs₂, henv⟩
      · obtain ⟨n', hu⟩ := hcalls.ub response src (n := 0)
          ((enter_iff response (TraceEnd.notStuck_error _ _)).2
            ⟨_, _, hen, Func.callBody_iff.1 (hub _ _)⟩)
        exact .inl (CCfg.Allows.ofUB hu (Stream.ShowsRefined.of_prefix
          (Step.actsOf_isRefinedPrefix (List.IsRefinedPrefix.append_left tr hpre)) T))
      · exact .inr ⟨_, u ++ t₁, _, hcalls.enter hen hE,
          CCfg.Guard.entry (accepted.1 same) hen' hE hE' henv hs₂,
          Step.actsOf_isRefinedBy (List.IsRefinedBy.append tr ht₁), sym, hg⟩
    · obtain rfl := hE'.silent hooks.silent
      rw [List.append_nil]
      exact .inl (hcalls.allows response src hone (Step.actsOf_isRefinedBy tr)
        (boxes.allows_call lay names ρ items surface access ⟨sym, hg⟩ same hvals hbefore
          (accepted.2 same) (enterExh_of_entered hen' hE' hshow) hcl))
  · have hhead : Head response src 0 f env o os s (.error (r, u)) :=
      .call hreg hargs hT picked (.fault picked h)
    exact .inl (CCfg.Allows.ofUB (M := src) (c := CCfg.run f env (o :: os) s)
      ((head_iff (M := src) response (TraceEnd.notStuck_error _ _)).2 hhead)
      (Stream.ShowsRefined.of_prefix (Step.actsOf_isRefinedPrefix (pre.append_right _)) T))

/-- A target's callback that enters a function, at a guarded waiting pair,
is followed by the source's callback of the function that the world
invites, or the source allows the target's stream. -/
theorem Conditions.stepCallback (hooks : CallbackHooksLaws lay ρ items)
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (mono : surface.Monotone)
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    (hone : letI := markedOps (d := d) lay ρ items
      OneStep (markedResponse (d := d) lay names surface access))
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
    {ts : List d.Ty} {phase phase' : CallBoundary d} {s s' : TraceState N (unitsOf lay)}
    (hc : CCfg.Guard G gate (.wait f env o os name ts phase s) (.wait f env' o os name ts phase' s'))
    {g' : Func d} {vs : List (DVal d)} {t' : List (Step (Acts d))} {s₁' : TraceState N (unitsOf lay)}
    {body' : List (Operation d)} {genv' : Env d}
    (hr' : markedResponse (d := d) lay names surface access tgt name ts (returnTypes o.op) phase' s'
      (.ok (.invoke g' vs, t', s₁')))
    (hen' : g'.enter vs = .ok (body', genv'))
    {t₁' : List (Step (Acts d))} {s₂' : TraceState N (unitsOf lay)} {env₁' : Env d}
    (hE' : letI := markedOps (d := d) lay ρ items
      Func.TEnters (Step (Acts d)) g' vs s₁' t₁' s₂' env₁')
    {T : Nat → Option (Acts d)} {K : Nat → Nat}
    (hshow : letI := markedOps (d := d) lay ρ items
      TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt
        (.run g' env₁' body' s₂')) T K)
    (hcl : Stream.Closed T) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.wait f env o os name ts phase s)
        (Stream.cat (Step.actsOf (t' ++ t₁')) T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.wait f env o os name ts phase s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.run g' env₁' body' s₂') ∧
        Step.actsOf t ⊑ Step.actsOf (t' ++ t₁') ∧ ∃ sym, src.func? sym = some g' := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  dsimp only
  have pair := guards.matches_wait lay names ρ items surface access tables mono (CCfg.Guard.wait_gate hc)
  obtain ⟨g, t, s₁, rfl, inv, hr, hit⟩ := pair.invoke hr'
  have invited := guards.invites name ts (returnTypes o.op) g vs s₁ s₁' hit
  have hs₁ : s₁ ⊑ s₁' := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hit; exact h
  have hcalls : CCfg.Calls response src (.wait f env o os name ts phase s) 0 t s₁ g vs :=
    .callback inv
  by_cases same : g = rename g
  · rw [← same] at hen' hE' ⊢
    obtain ⟨sym, hsym⟩ := hit.named
    rcases Func.TEnters.allowedBody hooks.monotone (refl vs) hs₁ hE' with
      ⟨r, t₁, hub, hpre⟩ | ⟨t₁, s₂, env₁, hE, ht₁, hs₂, henv⟩
    · obtain ⟨n', hu⟩ := hcalls.ub response src (n := 0)
        ((enter_iff response (TraceEnd.notStuck_error _ _)).2
          ⟨_, _, hen', Func.callBody_iff.1 (hub _ _)⟩)
      have hsr := Stream.ShowsRefined.of_prefix
        (List.IsRefinedPrefix.append_left hr (Step.actsOf_isRefinedPrefix hpre)) T
      rw [← Step.actsOf_append, ← Step.actsOf_append] at hsr
      exact .inl (CCfg.Allows.ofUB hu hsr)
    · refine .inr ⟨_, t ++ t₁, _, hcalls.enter hen' hE,
        CCfg.Guard.entry (invited.1 same) hen' hE hE' henv hs₂, ?_, sym, hsym⟩
      rw [Step.actsOf_append, Step.actsOf_append]
      exact List.IsRefinedBy.append hr (Step.actsOf_isRefinedBy ht₁)
  · obtain rfl := hE'.silent hooks.silent
    rw [List.append_nil]
    exact .inl (hcalls.allows response src hone hr
      (boxes.allows_call lay names ρ items surface access hit.named same (refl _) hs₁
        (invited.2 same) (enterExh_of_entered hen' hE' hshow) hcl))

/-- A target's tail call that enters a function, at a guarded pair of
frames, is followed by the source's tail call of the function that the
guard selects, or the source allows the target's stream, with the default
hooks at the places of both modules' functions where it may reach a black
box (#293). -/
theorem Conditions.stepTail (hooks : CallbackHooksLaws lay ρ items)
    (h293 : (letI := markedOps (d := d) lay ρ items
      src.HooksDefaultOn₂ (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))) tgt) ∨
      ∀ g, (∃ sym, src.func? sym = some g) → g = rename g)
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
    {t₁' : List (Step (Acts d))} {s₂' : TraceState N (unitsOf lay)} {env₁' : Env d}
    (hE' : letI := markedOps (d := d) lay ρ items
      Func.TTailEnters (Step (Acts d)) g' vs'.toDVals before' t₁' s₂' env₁')
    {T : Nat → Option (Acts d)} {K : Nat → Nat}
    (hshow : letI := markedOps (d := d) lay ρ items
      TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt
        (.run g' env₁' body' s₂')) T K)
    (hcl : Stream.Closed T) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.run f env (o :: os) s) (Stream.cat (Step.actsOf (u' ++ t₁')) T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.run f env (o :: os) s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.run g' env₁' body' s₂') ∧
        Step.actsOf t ⊑ Step.actsOf (u' ++ t₁') ∧ ∃ sym, src.func? sym = some g' := by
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
    · rw [← same] at hen' hE' ⊢
      obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy hvals hen'
      rcases Func.TTailEnters.allowedBody hooks.monotone hvals hbefore hE' with
        ⟨r, t₁, hub, hpre⟩ | ⟨t₁, s₂, env₁, hE, ht₁, hs₂, henv⟩
      · obtain ⟨n', hu⟩ : ∃ n', CCfg.ub response src (.run f env (o :: os) s) n' r (u ++ t₁) :=
          ⟨_, (head_iff response (TraceEnd.notStuck_error _ _)).2
            (.tail hreg hargs hT hos (sel.at 0) hg hgr hen (hub _ _))⟩
        exact .inl (CCfg.Allows.ofUB hu
          (Stream.ShowsRefined.of_prefix
            (Step.actsOf_isRefinedPrefix (List.IsRefinedPrefix.append_left tr hpre)) T))
      · exact .inr ⟨_, u ++ t₁, _, .tail hreg hargs hT hos sel hg hgr hen hE,
          CCfg.Guard.tailEntry (accepted.1 same) hen' hE hE' henv hs₂,
          Step.actsOf_isRefinedBy (List.IsRefinedBy.append tr ht₁), sym, hg⟩
    · have hd := h293.resolve_right fun h => same (h g ⟨sym, hg⟩)
      obtain ⟨rfl, rfl, rfl⟩ := hE'.eq_default (hd.2.func hg')
      rw [← Func.enter_env hen'] at hshow
      obtain ⟨body, genv, hen, hal⟩ := BlackBoxes.allows_box lay names ρ items surface access boxes
        ⟨sym, hg⟩ same (hd.1.func hg) (hd.2.func hg') hvals (TraceState.IsRefinedBy.exit hbefore) (accepted.2 same) hen' hshow hcl
      have hgenv : genv = g.bindParams vs.toDVals := Func.enter_env hen
      subst hgenv
      exact .inl (allows_of_move lay names ρ items surface access hooks hone hU
        (.tail hreg hargs hT hos sel hg hgr hen (Func.TTailEnters.default (hd.1.func hg)))
        (Step.actsOf_isRefinedBy (by simpa only [List.append_nil] using tr)) hal)
  · have hhead : Head response src 0 f env o os s (.error (r, u)) :=
      .tailFault hreg hargs hT hos picked h
    exact .inl (CCfg.Allows.ofUB (M := src) (c := CCfg.run f env (o :: os) s)
      ((head_iff (M := src) response (TraceEnd.notStuck_error _ _)).2 hhead)
      (Stream.ShowsRefined.of_prefix (Step.actsOf_isRefinedPrefix (pre.append_right _)) T))

end Koan.CallbackWorld
