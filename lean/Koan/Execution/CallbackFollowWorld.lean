import Koan.Execution.CallbackFollowCall
import Koan.Execution.CallbackGuard

/-!
# The source follows a request and a callback's return

A target's exchange with the world that the target's branch never finishes
is followed move by move. At a request, the source selects a call of the
same declaration whose phases the gate relates (`Conditions.stepRequest`);
at a marked declaration's call, a call that enters the same frame with the
same slots (`Conditions.stepFrame`).
At a guarded waiting pair the world makes the same transfer
(`Conditions.matches_wait`), and a callback that returns in the target is
answered by a source callback that returns with the gate at the next phases
(`Conditions.stepBack`, by `Conditions.resumes`). A source call or callback
that hits UB first allows the target's stream.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d}

/-- UB of a waiting declaration's exchange is UB of its configuration. -/
theorem CCfg.ub_of_exchange {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {name : Name} {ts : List d.Ty} {phase : CallBoundary d} {s : TraceState N w} {n : Nat}
    {r : String} {mt : List (Step A)}
    (h : (AtExchange (respond M name ts (returnTypes o.op)) (fun k => enter respond M k) n phase).run s
      (.error (r, mt))) :
    CCfg.ub respond M (.wait f env o os name ts phase s) n r mt :=
  (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, mt, h, rfl⟩))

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

/-- At phases that the gate relates, the world makes the same transfer to
the source and to the target. -/
theorem Conditions.matches_wait
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (mono : surface.Monotone)
    {name : Name} {ts rs : List d.Ty} {phase phase' : CallBoundary d} {s s' : TraceState N (unitsOf lay)}
    (h : gate name ts rs phase s phase' s') :
    Matches rename (Invited (gate name ts rs) surface access names src tgt rename name ts rs)
      (markedResponse (d := d) lay names surface access src name ts rs phase s)
      (markedResponse (d := d) lay names surface access tgt name ts rs phase' s') := by
  obtain ⟨related, states, escaped⟩ := guards.agrees name ts rs phase s phase' s' h
  cases related <;>
    apply matches_invited (gate name ts rs) _ surface mono access names tables name ts rs states _ h escaped
  all_goals constructor <;> assumption

/-- A target's request of a declaration at a guarded pair of frames is
followed by the source's request of the same declaration, whose phases the
gate relates, or the source allows the target's stream when its pick hits
UB first. -/
theorem Conditions.stepRequest
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (decs : ∀ sym ts rs, src.declares sym ts rs = tgt.declares sym ts rs)
    (admit : ∀ ts rs x, src.callable ts rs x = true → tgt.callable ts rs x = true)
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
    (hg' : tgt.func? sym = none) (hd' : tgt.declares sym ts (returnTypes o.op) = true)
    (externs : ∀ sym ts rs, src.externOf? sym ts rs = tgt.externOf? sym ts rs)
    (hm' : ∀ e, tgt.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e → e.marked = false)
    (T : Nat → Option (Acts d)) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.run f env (o :: os) s) (Stream.cat (Step.actsOf u') T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.run f env (o :: os) s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.wait f env' o os sym ts (.invoke vs'.toDVals) before') ∧
        Step.actsOf t ⊑ Step.actsOf u' := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  dsimp only
  have matched := hc.run_matched
  obtain ⟨args, hargs, hr⟩ := matched.env.operands hargs'
  have hg : src.func? sym = none := by
    cases h : src.func? sym with
    | none => rfl
    | some g => simp [tables.lookup, h] at hg'
  have hd : src.declares sym ts (returnTypes o.op) = true := (decs _ _ _).trans hd'
  have hm : ∀ e, src.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e → e.marked = false :=
    fun e he => hm' e ((Module.externAt?_congr externs _ _ _ _).symm.trans he)
  rcases sel'.source hr matched.s admit hpick with candidate | ⟨picked, r, u, h, pre⟩
  · obtain ⟨vs, u, before, ⟨sel, hvs, tr, hbefore⟩, accepted⟩ :=
      guards.select hc.run_guarded hargs hargs' hreg hT sel' candidate
    simp only [hg] at accepted
    exact .inr ⟨_, u, _, .request hreg hargs hT sel hg hd hm,
      .wait rfl matched.env rfl rfl rfl rfl accepted, Step.actsOf_isRefinedBy tr⟩
  · have hhead : Head response src 0 f env o os s (.error (r, u)) :=
      .call hreg hargs hT picked (.fault picked h)
    exact .inl (CCfg.Allows.ofUB (M := src) (c := CCfg.run f env (o :: os) s)
      ((head_iff (M := src) response (TraceEnd.notStuck_error _ _)).2 hhead)
      (Stream.ShowsRefined.of_prefix (Step.actsOf_isRefinedPrefix pre) T))

/-- A target's call of a marked declaration at a guarded pair of frames,
which frames its slots and arguments, is followed by the source's framed call
of the same declaration with the same slots, whose phases the gate relates,
or the source allows the target's stream when its pick hits UB first. -/
theorem Conditions.stepFrame
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (decs : ∀ sym ts rs, src.declares sym ts rs = tgt.declares sym ts rs)
    (admit : ∀ ts rs x, src.callable ts rs x = true → tgt.callable ts rs x = true)
    (externs : ∀ sym ts rs, src.externOf? sym ts rs = tgt.externOf? sym ts rs)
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
    (hg' : tgt.func? sym = none) (hd' : tgt.declares sym ts (returnTypes o.op) = true) {e : Extern d}
    (he' : tgt.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e) (hmk : e.marked = true)
    {slots : List (Option (DVal d))} {t₁' t₂' : List (Step (Acts d))} {s₁' s₂' : TraceState N (unitsOf lay)}
    {a' : List (DVal d)}
    (hsl' : letI := markedOps (d := d) lay ρ items
      resultSlots (m := TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))
      (padAttrs (returnTypes o.op).length e.resultAttrs) (returnTypes o.op) before' (.ok (slots, t₁', s₁')))
    (ha' : letI := markedOps (d := d) lay ρ items
      enterArgs (m := TraceM (Step (Acts d)) (TraceState N (unitsOf lay))) (Func.paramAttrsAll e.func)
      vs'.toDVals { s₁' with mem := s₁'.mem.enter } (.ok (a', t₂', s₂')))
    (T : Nat → Option (Acts d)) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.run f env (o :: os) s) (Stream.cat (Step.actsOf (u' ++ (t₁' ++ t₂'))) T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.run f env (o :: os) s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.framed f env' o os sym ts (padAttrs (returnTypes o.op).length e.resultAttrs)
          slots (.invoke (hiddenSlots slots ++ a')) s₂') ∧
        Step.actsOf t ⊑ Step.actsOf (u' ++ (t₁' ++ t₂')) := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  dsimp only
  have matched := hc.run_matched
  obtain ⟨args, hargs, hr⟩ := matched.env.operands hargs'
  have hg : src.func? sym = none := by
    cases h : src.func? sym with
    | none => rfl
    | some g => simp [tables.lookup, h] at hg'
  have hd : src.declares sym ts (returnTypes o.op) = true := (decs _ _ _).trans hd'
  have he : src.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e :=
    (Module.externAt?_congr externs _ _ _ _).trans he'
  rcases sel'.source hr matched.s admit hpick with candidate | ⟨picked, r, u, h, pre⟩
  · obtain ⟨vs, u, before, ⟨sel, hvs, tr, hbefore⟩, accepted⟩ :=
      guards.select hc.run_guarded hargs hargs' hreg hT sel' candidate
    simp only [hg] at accepted
    obtain ⟨t₁, s₁, a, t₂, s₂, hsl, ha, ht₁, ht₂, hgate⟩ := guards.frames he hmk accepted hsl' ha'
    refine .inr ⟨_, u ++ (t₁ ++ t₂), _, .frame hreg hargs hT sel hg hd he hmk hsl ha,
      .framed matched.env hgate, ?_⟩
    simp only [Step.actsOf_append]
    exact List.IsRefinedBy.append (Step.actsOf_isRefinedBy tr)
      (List.IsRefinedBy.append (Step.actsOf_isRefinedBy ht₁) (Step.actsOf_isRefinedBy ht₂))
  · have hhead : Head response src 0 f env o os s (.error (r, u)) :=
      .call hreg hargs hT picked (.fault picked h)
    exact .inl (CCfg.Allows.ofUB (M := src) (c := CCfg.run f env (o :: os) s)
      ((head_iff (M := src) response (TraceEnd.notStuck_error _ _)).2 hhead)
      (Stream.ShowsRefined.of_prefix (by
        rw [Step.actsOf_append]
        exact (Step.actsOf_isRefinedPrefix pre).append_right _) T))

/-- A target's callback that returns, at a guarded waiting pair, is
followed by a source callback that returns, whose acts the target's refine,
with the gate at the next phases, or the source allows the target's stream
when its callback hits UB first. -/
theorem Conditions.stepBack
    (guards : Conditions lay names ρ items surface access G atCall gate src tgt rename)
    (tables : Tables access rename src tgt) (mono : surface.Monotone)
    (bodies : ∀ g args a args' b, (∃ sym, src.func? sym = some g) → args ⊑ args' → a ⊑ b →
      EntryFor lay ρ items G atCall rename g args a args' b → ∀ k out,
      (enterBody lay names ρ items surface access tgt k (rename g) args').run b out →
      TAllowed (fun m => (enterBody lay names ρ items surface access src m g args).run a) out)
    (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
    {ts : List d.Ty} {phase phase' : CallBoundary d} {s s' : TraceState N (unitsOf lay)}
    (hc : CCfg.Guard G gate (.wait f env o os name ts phase s) (.wait f env' o os name ts phase' s'))
    {g' : Func d} {vs : List (DVal d)} {t' u' : List (Step (Acts d))}
    {s₁' s₂' : TraceState N (unitsOf lay)} {U k' : Nat} {ret' : List (DVal d)}
    (hr' : markedResponse (d := d) lay names surface access tgt name ts (returnTypes o.op) phase' s'
      (.ok (.invoke g' vs, t', s₁')))
    (hen' : (enterBody lay names ρ items surface access tgt U g' vs).run s₁'
      (.ok (.ok (.ret (ret', k')), u', s₂')))
    (T : Nat → Option (Acts d)) :
    letI := markedOps (d := d) lay ρ items
    let response := markedResponse (d := d) lay names surface access
    CCfg.Allows response src (.wait f env o os name ts phase s)
        (Stream.cat (Step.actsOf (t' ++ u')) T) ∨
      ∃ (c₁ : CCfg d N (unitsOf lay)) (t : List (Step (Acts d))) (F : Nat),
        CCfg.Move response src (.wait f env o os name ts phase s) c₁ t F ∧
        CCfg.Guard G gate c₁ (.wait f env' o os name ts (.returned ret') s₂') ∧
        Step.actsOf t ⊑ Step.actsOf (t' ++ u') := by
  letI := markedOps (d := d) lay ρ items
  let response := markedResponse (d := d) lay names surface access
  dsimp only
  have gateAt := CCfg.Guard.wait_gate hc
  have pair := guards.matches_wait lay names ρ items surface access tables mono gateAt
  have henv : env.IsRefinedBy env' := by cases hc; assumption
  obtain ⟨g, t, s₁, rfl, inv, hr, hit⟩ := pair.invoke hr'
  have invited := guards.invites name ts (returnTypes o.op) g vs s₁ s₁' hit
  have hs₁ : s₁ ⊑ s₁' := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hit; exact h
  rcases bodies g vs s₁ vs s₁' hit.named (refl _) hs₁ invited U _ hen' with
    ub | ⟨N₀, vs₀, k₀, v, after, ret, hvs, hv, hs⟩
  · obtain ⟨m, why, ut, early, pre⟩ := someUB_of_body inv hr ub
    exact .inl (CCfg.Allows.ofUB (CCfg.ub_of_exchange early) (Stream.ShowsRefined.of_prefix pre T))
  · obtain ⟨m, out, l, tr, last, hbody, -, hren, -, afterGate⟩ :=
      guards.resumes name ts (returnTypes o.op) _ _ _ _ hit _ _ _ _ _ hen'
        ⟨N₀, vs₀, k₀, v, after, ret, hvs, hv, hs, trivial⟩
    refine .inr ⟨_, t ++ tr, _, .back inv hbody, .wait rfl henv rfl rfl rfl rfl afterGate, ?_⟩
    rw [Step.actsOf_append, Step.actsOf_append]
    exact List.IsRefinedBy.append hr hren

end Koan.CallbackWorld
