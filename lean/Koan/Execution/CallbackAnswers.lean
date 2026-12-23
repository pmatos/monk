import Koan.Execution.CallbackNextMoves

/-!
# The world's answers to a call that it finishes

The target's branch reaches a declaration by a `request`, and may then go
on by the world's responses: a `back` for each callback that returns, until
the world finishes the call (`CCfg.Answers`); a marked call that enters its
frame goes on so too (`frameBack`, `frameFinish`). Those moves are one
completed exchange: the declaration's whole dispatch, at a budget large
enough for every callback's return (`CCfg.Answers.exchange`). So the
request and its answers are one call that returns to the caller's frame,
which the source follows as a whole, by the continuation that `Keeps`
selects (`Koan.Execution.CallbackFollowCall`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- The world's answers to a waiting declaration, until it finishes the
call: a `back` for each callback that returns, then the `finish`, to the
caller's frame, after the marked trace of all of them. -/
inductive CCfg.Answers : CCfg d N w → CCfg d N w → List (Step A) → Prop
  | finish {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {phase : CallBoundary d} {s s₁ : TraceState N w} {vs : List (DVal d)}
      {t : List (Step A)} :
      respond M name ts (returnTypes o.op) phase s (.ok (.finish vs, t, s₁)) →
      vs.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = vs.length →
      CCfg.Answers (.wait f env o os name ts phase s)
        (.run f ((o.results.map (·.1)).zip vs ++ env) os s₁) t
  | back {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {phase : CallBoundary d} {s s₁ s₂ : TraceState N w} {g : Func d}
      {vs ret : List (DVal d)} {t t' t'' : List (Step A)} {U k : Nat} {c : CCfg d N w} :
      respond M name ts (returnTypes o.op) phase s (.ok (.invoke g vs, t, s₁)) →
      (enter respond M U g vs).run s₁ (.ok (.ok (.ret (ret, k)), t', s₂)) →
      CCfg.Answers (.wait f env o os name ts (.returned ret) s₂) c t'' →
      CCfg.Answers (.wait f env o os name ts phase s) c (t ++ t' ++ t'')
  | frameFinish {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))} {phase : CallBoundary d}
      {s s₁ s₂ : TraceState N w} {vs ws : List (DVal d)} {t t' : List (Step A)} :
      respond M name ts (requestedResults (returnTypes o.op) slots) phase s (.ok (.finish vs, t, s₁)) →
      vs.map (·.1) = requestedResults (returnTypes o.op) slots →
      leaveResults (m := TraceM (Step A) (TraceState N w)) as slots (fillSlots slots vs) s₁ (.ok (ws, t', s₂)) →
      ws.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = ws.length →
      CCfg.Answers (.framed f env o os name ts as slots phase s)
        (.run f ((o.results.map (·.1)).zip ws ++ env) os { s₂ with mem := s₂.mem.exit }) (t ++ t')
  | frameBack {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))} {phase : CallBoundary d}
      {s s₁ s₂ : TraceState N w} {g : Func d} {vs ret : List (DVal d)} {t t' t'' : List (Step A)}
      {U k : Nat} {c : CCfg d N w} :
      respond M name ts (requestedResults (returnTypes o.op) slots) phase s (.ok (.invoke g vs, t, s₁)) →
      (enter respond M U g vs).run s₁ (.ok (.ok (.ret (ret, k)), t', s₂)) →
      CCfg.Answers (.framed f env o os name ts as slots (.returned ret) s₂) c t'' →
      CCfg.Answers (.framed f env o os name ts as slots phase s) c (t ++ t' ++ t'')

/-- What the answers to a waiting declaration end in: its caller's frame,
with the values that the declaration's whole exchange returns, at some
budget. -/
def CCfg.AnswerEnd (c₀ c : CCfg d N w) (tr : List (Step A)) : Prop :=
  match c₀ with
  | .wait f env o os name ts phase s =>
    ∃ vs after n left, c = .run f ((o.results.map (·.1)).zip vs ++ env) os after ∧
      vs.map (·.1) = returnTypes o.op ∧ (o.results.map (·.1)).length = vs.length ∧
      (AtExchange (respond M name ts (returnTypes o.op)) (fun k => enter respond M k) n phase).run s
        (.ok (.ok (.ret (vs, left)), tr, after))
  | .framed f env o os name ts as slots phase s =>
    ∃ ws after n left, c = .run f ((o.results.map (·.1)).zip ws ++ env) os after ∧
      ws.map (·.1) = returnTypes o.op ∧ (o.results.map (·.1)).length = ws.length ∧
      (framedCall respond M n name ts as slots (returnTypes o.op) phase).run s
        (.ok (.ok (.ret (ws, left)), tr, after))
  | .run .. => False

variable {respond M}

/-- The answers to a waiting declaration are its whole exchange with the
world, which returns at some budget. A callback's return at any budget is
one at a larger budget, so one budget serves every callback. -/
theorem CCfg.Answers.exchange
    {c₀ c : CCfg d N w} {tr : List (Step A)} (h : CCfg.Answers respond M c₀ c tr) :
    CCfg.AnswerEnd respond M c₀ c tr := by
  induction h with
  | finish hr hty hlen =>
    exact ⟨_, _, 0, 0, rfl, hty, hlen, (completed_iff _ _ (by trivial)).2 (.finish hr)⟩
  | @back f env o os name ts phase s s₁ s₂ g vs ret t t' t'' U k c hr hen _ ih =>
    obtain ⟨vs', after, n₀, left₀, rfl, hty, hlen, hx⟩ := ih
    have hen' := enter_up respond M (n₀ + U + k + 1) U g vs s₁ _ hen trivial
    have hb : n₀ ≤ min (k + (n₀ + U + k + 1)) (U + (n₀ + U + k + 1) - 1) := by omega
    have hx' := exchange_up (min (k + (n₀ + U + k + 1)) (U + (n₀ + U + k + 1) - 1) - n₀)
      (respond M name ts (returnTypes o.op)) (enter respond M) n₀
      (fun k _ g vs => enter_up respond M _ k g vs) n₀ (Nat.le_refl _) (.returned ret) s₂ _ hx trivial
    rw [Nat.add_sub_cancel' hb] at hx'
    have hc := Completed.resume (n := U + (n₀ + U + k + 1) - 1) hr
      (by rw [show U + (n₀ + U + k + 1) - 1 + 1 = U + (n₀ + U + k + 1) by omega]; exact hen') hx'
    have hc' : Completed (respond M name ts (returnTypes o.op)) (fun k => enter respond M k) phase s
        (U + (n₀ + U + k + 1) - 1 + 1)
        (.ok (.ok (.ret (vs', left₀ + (min (k + (n₀ + U + k + 1)) (U + (n₀ + U + k + 1) - 1) - n₀))),
          t ++ t' ++ t'', after)) := by
      simpa only [TraceEnd.after, TraceEnd.addLeft, List.append_assoc] using hc
    exact ⟨vs', after, _, _, rfl, hty, hlen, (completed_iff _ _ (by trivial)).2 hc'⟩
  | frameFinish hr hvs hl hty hlen =>
    exact ⟨_, _, 0, 0, rfl, hty, hlen, framedCall_finish respond M hr hvs hl⟩
  | @frameBack f env o os name ts as slots phase s s₁ s₂ g vs ret t t' t'' U k c hr hen _ ih =>
    obtain ⟨ws, after, n₀, left₀, rfl, hty, hlen, hx⟩ := ih
    have hen' := enter_up respond M (n₀ + U + k + 1) U g vs s₁ _ hen trivial
    have hb : n₀ ≤ min (k + (n₀ + U + k + 1)) (U + (n₀ + U + k + 1) - 1) := by omega
    have hx' := framedCall_up respond M (min (k + (n₀ + U + k + 1)) (U + (n₀ + U + k + 1) - 1) - n₀) n₀ name ts
      as slots (returnTypes o.op) (.returned ret) s₂ _ hx trivial
    rw [Nat.add_sub_cancel' hb] at hx'
    have hback := framedCall_back respond M (m := U + (n₀ + U + k + 1) - 1) (phase := phase) hr
      (by rw [show U + (n₀ + U + k + 1) - 1 + 1 = U + (n₀ + U + k + 1) by omega]; exact hen') _ hx'
    refine ⟨ws, after, U + (n₀ + U + k + 1) - 1 + 1,
      left₀ + (min (k + (n₀ + U + k + 1)) (U + (n₀ + U + k + 1) - 1) - n₀), rfl, hty, hlen, ?_⟩
    simpa only [TraceEnd.after, TraceEnd.addLeft, List.append_assoc] using hback

end Koan.CallInteraction
