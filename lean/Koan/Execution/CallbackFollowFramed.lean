import Koan.Execution.CallbackFollowFrame

/-!
# The source's step at a guarded pair of framed calls

A marked declaration's call waits on the world inside its frame (#353).
At a guarded pair of such calls the target's branch does not finish the
exchange (`Unfinished`), so the target's move is a callback that returns
(`Conditions.stepFramedBack`) or one that never does
(`Conditions.stepFramedCallback`). Both follow as at a waiting pair, with
the results that the slots leave to the world (`Setting.stepFramed`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d}

/-- UB of a framed call's exchange is UB of its configuration. -/
theorem CCfg.framed_ub_of_exchange {f : Func d} {env : Env d} {o : Operation d}
    {os : List (Operation d)} {name : Name} {ts : List d.Ty} {as : List (List Attr)}
    {slots : List (Option (DVal d))} {phase : CallBoundary d} {s : TraceState N w} {n : Nat}
    {r : String} {mt : List (Step A)}
    (h : (AtExchange (respond M name ts (requestedResults (returnTypes o.op) slots))
      (fun k => enter respond M k) n phase).run s (.error (r, mt))) :
    CCfg.ub respond M (.framed f env o os name ts as slots phase s) n r mt :=
  CCfg.framed_of_exchange respond M h (fun _ _ _ h => nomatch h)

end Koan.CallInteraction

namespace Koan.CallbackWorld

open Memory CallInteraction

section Steps

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}

/-- A target's callback that returns, at a guarded pair of framed calls, is
followed by a source callback that returns, whose acts the target's refine,
with the gate at the next phases, or the source allows the target's stream
when its callback hits UB first. -/
theorem Conditions.stepFramedBack
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (mono : surface.Monotone)
    (bodies : ∀ g args a args' b, (∃ sym, src.func? sym = some g) → args ⊑ args' → a ⊑ b →
      EntryFor lay ρ items G atCall rename g args a args' b → ∀ k out,
      (enterBody lay names ρ items surface access tgt k (rename g) args').run b out →
      TAllowed (fun m => (enterBody lay names ρ items surface access src m g args).run a) out)
    (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
    {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))}
    {phase phase' : CallBoundary d} {s s' : TraceState N (unitsOf lay)}
    (henv : env.IsRefinedBy env')
    (gateAt : gate name ts (requestedResults (returnTypes o.op) slots) phase s phase' s')
    {g' : Func d} {vs : List (DVal d)} {t' u' : List (Step (Acts d))}
    {s₁' s₂' : TraceState N (unitsOf lay)} {U k' : Nat} {ret' : List (DVal d)}
    (hr' : markedResponse (d := d) lay names surface access tgt name ts
      (requestedResults (returnTypes o.op) slots) phase' s' (.ok (.invoke g' vs, t', s₁')))
    (hen' : (enterBody lay names ρ items surface access tgt U g' vs).run s₁'
      (.ok (.ok (.ret (ret', k')), u', s₂')))
    (T : Nat → Option (Acts d)) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.framed f env o os name ts as slots phase s)
        (Stream.cat (Step.actsOf (t' ++ u')) T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.framed f env o os name ts as slots phase s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.framed f env' o os name ts as slots (.returned ret') s₂') ∧
        Step.actsOf t ⊑ Step.actsOf (t' ++ u') := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  dsimp only
  have pair := guards.matches_wait lay names ρ items surface access tables mono gateAt
  obtain ⟨g, t, s₁, rfl, inv, hr, hit⟩ := pair.invoke hr'
  have invited := guards.invites name ts _ g vs s₁ s₁' hit
  have hs₁ : s₁ ⊑ s₁' := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hit; exact h
  rcases bodies g vs s₁ vs s₁' hit.named (refl _) hs₁ invited U _ hen' with
    ub | ⟨N₀, vs₀, k₀, v, after, ret, hvs, hv, hs⟩
  · obtain ⟨m, why, ut, early, pre⟩ := someUB_of_body inv hr ub
    exact .inl (CCfg.Allows.ofUB (CCfg.framed_ub_of_exchange early) (Stream.ShowsRefined.of_prefix pre T))
  · obtain ⟨m, out, l, tr, last, hbody, -, hren, -, afterGate⟩ :=
      guards.resumes name ts _ _ _ _ _ hit _ _ _ _ _ hen'
        ⟨N₀, vs₀, k₀, v, after, ret, hvs, hv, hs, trivial⟩
    refine .inr ⟨_, t ++ tr, _, .frameBack inv hbody, .framed henv afterGate, ?_⟩
    rw [Step.actsOf_append, Step.actsOf_append]
    exact List.IsRefinedBy.append hr hren

/-- A target's callback that enters a function, at a guarded pair of framed
calls, is followed by the source's callback of the function that the world
invites, or the source allows the target's stream. -/
theorem Conditions.stepFramedCallback (hooks : CallbackHooksLaws lay ρ items)
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (mono : surface.Monotone)
    (boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall)
    (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    (hone : letI := markedOps (d := d) lay ρ items
      OneStep (markedResponse (d := d) lay names surface access))
    {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
    {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))}
    {phase phase' : CallBoundary d} {s s' : TraceState N (unitsOf lay)}
    (gateAt : gate name ts (requestedResults (returnTypes o.op) slots) phase s phase' s')
    {g' : Func d} {vs : List (DVal d)} {t' : List (Step (Acts d))} {s₁' : TraceState N (unitsOf lay)}
    {body' : List (Operation d)} {genv' : Env d}
    (hr' : markedResponse (d := d) lay names surface access tgt name ts
      (requestedResults (returnTypes o.op) slots) phase' s' (.ok (.invoke g' vs, t', s₁')))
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
    CCfg.Allows response src (.framed f env o os name ts as slots phase s)
        (Stream.cat (Step.actsOf (t' ++ t₁')) T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.framed f env o os name ts as slots phase s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.run g' env₁' body' s₂') ∧
        Step.actsOf t ⊑ Step.actsOf (t' ++ t₁') ∧ ∃ sym, src.func? sym = some g' := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  dsimp only
  have pair := guards.matches_wait lay names ρ items surface access tables mono gateAt
  obtain ⟨g, t, s₁, rfl, inv, hr, hit⟩ := pair.invoke hr'
  have invited := guards.invites name ts _ g vs s₁ s₁' hit
  have hs₁ : s₁ ⊑ s₁' := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hit; exact h
  have hcalls : CCfg.Calls response src (.framed f env o os name ts as slots phase s) 0 t s₁ g vs :=
    .frameCallback inv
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

end Steps

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  {lay : N → MemLayout} {names : Nat → N} {ρ : DialectEffects.Mem d → N} {items : RunItems}
  {surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)} {access : Permissions d}
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}
  {eligible : Func d → Prop}

/-- At a guarded pair of framed calls whose exchange the target's branch
does not finish, the source follows the target's move. -/
theorem Setting.stepFramed
    (hs : Setting lay names ρ items surface access G atCall gate src tgt rename eligible)
    {cs : Nat → CCfg d N (unitsOf lay)} {ts : Nat → List (Step (Acts d))} {Fs : Nat → Nat}
    {Ts : Nat → Nat → Option (Acts d)}
    (hmv : letI := markedOps (d := d) lay ρ items
      ∀ i, CCfg.Move (markedResponse (d := d) lay names surface access) tgt (cs i) (cs (i + 1))
        (ts i) (Fs i))
    (hshow : letI := markedOps (d := d) lay ρ items
      ∀ i, ∃ K, TShows (CCfg.exh (markedResponse (d := d) lay names surface access) tgt (cs i))
        (Ts i) K)
    (hcl : ∀ i, Stream.Closed (Ts i))
    (hcat : ∀ j m, Ts j = Stream.cat (Step.actsOf (TBranch.pre ts j m)) (Ts (j + m)))
    {j : Nat} {x : CCfg d N (unitsOf lay)} {f : Func d} {env' : Env d} {o : Operation d}
    {os : List (Operation d)} {name : Name} {ts₀ : List d.Ty} {as : List (List Attr)}
    {slots : List (Option (DVal d))} {phase' : CallBoundary d} {s' : TraceState N (unitsOf lay)}
    (hj : cs j = .framed f env' o os name ts₀ as slots phase' s')
    (hg : CCfg.Guard G gate x (cs j)) (hu : Unfinished lay names ρ items surface access tgt cs ts j) :
    Followed lay names ρ items surface access G gate src tgt eligible cs ts Ts j x := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  have hcat1 : Ts j = Stream.cat (Step.actsOf (ts j)) (Ts (j + 1)) := by
    rw [hcat j 1, TBranch.pre_one]
  have hmvj := hmv j
  rw [hj] at hmvj hg
  cases hg with
  | @framed _ env _ _ _ _ _ _ phase s _ _ _ henv gateAt =>
  have lift : ∀ {t' : List (Step (Acts d))}, ts j = t' →
      CCfg.Allows response src (.framed f env o os name ts₀ as slots phase s)
        (Stream.cat (Step.actsOf t') (Ts (j + 1))) →
      Followed lay names ρ items surface access G gate src tgt eligible cs ts Ts j
        (.framed f env o os name ts₀ as slots phase s) := fun ht hal => .inl (by rw [hcat1, ht]; exact hal)
  have showsNext : ∀ {c : CCfg d N (unitsOf lay)}, cs (j + 1) = c →
      ∃ K, TShows (CCfg.exh response tgt c) (Ts (j + 1)) K := fun h => h ▸ hshow (j + 1)
  generalize hc1 : cs (j + 1) = c1 at hmvj
  generalize htj : ts j = tj at hmvj
  generalize hFj : Fs j = Fj at hmvj
  cases hmvj with
  | frameFinish hr hvs hl hty hlen =>
    exact (hu ⟨1, by rw [hj, hc1, TBranch.pre_one, htj]; exact .frameFinish hr hvs hl hty hlen⟩).elim
  | frameBack hr hen =>
    rcases hs.guards.stepFramedBack lay names ρ items surface access hs.tables hs.mono hs.bodies hs.refl
        henv gateAt hr hen (Ts (j + 1)) with hal | ⟨c₁, t, F, hmove, hgd, hact⟩
    · exact lift htj hal
    · have hfr : Framed lay ρ items eligible c₁ := by
        cases hgd
        exact Framed.framed
      refine Followed.next (.single hmove) (by rw [hc1]; exact hgd) hfr ?_ (htj ▸ hact)
      rintro ⟨m, hA⟩
      rw [hc1] at hA
      refine hu ⟨m + 1, ?_⟩
      rw [hj, show j + (m + 1) = j + 1 + m by omega,
        show TBranch.pre ts j (m + 1) = ts j ++ TBranch.pre ts (j + 1) m from rfl, htj]
      exact .frameBack hr hen hA
  | frameCallback hr hen hE =>
    obtain ⟨K, hK⟩ := showsNext hc1
    rcases hs.guards.stepFramedCallback lay names ρ items surface access hs.hooks hs.tables hs.mono
        hs.boxes hs.refl hs.hone gateAt hr hen hE hK (hcl (j + 1)) with
      hal | ⟨c₁, t, F, hmove, hgd, hact, hcalled⟩
    · exact lift htj hal
    · exact Followed.next (.single hmove) (by rw [hc1]; exact hgd) (hs.framed_guard hgd hcalled hen)
        (Unfinished.run hc1) (htj ▸ hact)

end Koan.CallbackWorld
