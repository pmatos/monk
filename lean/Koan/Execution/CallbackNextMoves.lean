import Koan.Execution.CallbackChain
import Koan.Execution.CallbackControl
import Koan.Execution.CallbackFrameRuns

/-!
# A step to the next program point is a chain of moves

`Keeps` selects a source continuation as a `Next`: an op by its own rule, a
jump, or a whole call that returns, the dispatched body or the exchange
with the world included. The source's branch is made of moves, so each
`Next` is unfolded into a chain of them (`Next.moves`). A call of a
function of the module that returns is one `ret` move. A call of a
declaration is its `request`, then a `back` for each callback that
returns, then the world's `finish` (`exchange_moves`); a call of a marked
declaration is its `frame`, then the same inside its frame (`framed_moves`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d}

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] in
/-- Binding results that succeeds pairs as many names as values, before
the environment. -/
theorem Env.bind_inv {env next : Env d} {xs : List Name} {vs : List (DVal d)} {why : String}
    (h : env.bind xs vs why = .ok next) : xs.length = vs.length ∧ next = xs.zip vs ++ env := by
  unfold Env.bind at h
  split at h
  · exact ⟨‹_›, (Except.ok.inj h).symm⟩
  · cases h

/-- A completed exchange of a waiting declaration that returns values of
its results' types is a chain of moves to its caller's frame: a `back` for
each callback that returns, then the world's `finish`. -/
theorem exchange_moves
    {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
    {ts : List d.Ty} :
    ∀ n phase s vs left t after,
      (AtExchange (respond M name ts (returnTypes o.op)) (fun k => enter respond M k) n phase).run s
        (.ok (.ok (.ret (vs, left)), t, after)) →
      vs.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = vs.length →
      ∃ H, CCfg.Moves respond M (.wait f env o os name ts phase s)
        (.run f ((o.results.map (·.1)).zip vs ++ env) os after) t H := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro phase s vs left t after h hty hlen
    have hc := (completed_iff _ _ (by trivial)).1 h
    generalize hE : (.ok (.ok (.ret (vs, left)), t, after) : CompletedEnd d (Step A) (TraceState N w)) = E
      at hc
    cases hc with
    | fault => cases hE
    | bodyUB => cases hE
    | finish hr =>
      cases hE
      exact ⟨_, .single (.finish hr hty hlen)⟩
    | @resume m target args t₀ before vs₀ k u after₀ out hr hen hrest =>
      obtain ⟨mt₁, he₁, rfl⟩ := after_ret hE
      obtain ⟨mt₂, rfl, rfl⟩ := after_ret he₁.symm
      obtain ⟨H, hm⟩ := ih (min k m) (by omega) _ _ _ _ _ _ hrest hty hlen
      exact ⟨_, by simpa only [List.append_assoc] using CCfg.Moves.cons (.back hr hen) hm⟩

omit [DecidableEq N] [DialectCall d] in
/-- What is left of a marked call that returns gives values of its call's
result types, which leave the frame's result places. -/
theorem leaveCall_ret_inv {name : Name} {as : List (List Attr)} {slots : List (Option (DVal d))}
    {rs : List d.Ty} {vs ws : List (DVal d)} {k k' : Nat} {s s' : TraceState N w} {t : List (Step A)}
    (h : (leaveCall name as slots rs (.ret (vs, k))).run s (.ok (.ok (.ret (ws, k')), t, s'))) :
    vs.map (·.1) = requestedResults rs slots ∧
      leaveResults (m := TraceM (Step A) (TraceState N w)) as slots (fillSlots slots vs) s (.ok (ws, t, s')) ∧
      k' = k := by
  simp only [leaveCall] at h
  split at h
  · rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨ws₁, t₁, s₁, e₁, hl, hp, he⟩ | ⟨_, _, -, he⟩
    · cases (TraceM.run_except_pure _ _ _).1 hp
      simp only [TraceEnd.after, List.append_nil, Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
      exact ⟨‹_›, hl, rfl⟩
    · cases he
  · cases (TraceM.run_liftExcept _ _ _).1 h

/-- A marked call waiting inside its frame that returns has completed its
exchange with values of its call's result types, which left the frame's
result places, and then the frame. -/
theorem framedCall_ret_inv {n : Nat} {name : Name} {ts : List d.Ty} {as : List (List Attr)}
    {slots : List (Option (DVal d))} {rs : List d.Ty} {phase : CallBoundary d} {s after : TraceState N w}
    {ws : List (DVal d)} {left : Nat} {t : List (Step A)}
    (h : (framedCall respond M n name ts as slots rs phase).run s (.ok (.ok (.ret (ws, left)), t, after))) :
    ∃ vs t₁ s₁ t₂ s₂, (AtExchange (respond M name ts (requestedResults rs slots)) (fun k => enter respond M k)
        n phase).run s (.ok (.ok (.ret (vs, left)), t₁, s₁)) ∧ vs.map (·.1) = requestedResults rs slots ∧
      leaveResults (m := TraceM (Step A) (TraceState N w)) as slots (fillSlots slots vs) s₁ (.ok (ws, t₂, s₂)) ∧
      t = t₁ ++ t₂ ∧ after = { s₂ with mem := s₂.mem.exit } := by
  obtain ⟨e', hx, he⟩ := h
  rcases e' with ⟨_, _⟩ | ⟨y, t', s''⟩
  · cases he
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rcases (TraceM.run_except_bind _ _ _ _).1 hx with
    ⟨a, t₁, s₁, e₁, hr, hl, he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
  · cases a with
    | fuelExhausted =>
      cases (TraceM.run_except_pure _ _ _).1 hl
      simp [TraceEnd.after] at he
    | ret p =>
      obtain ⟨vs, k₁⟩ := p
      rcases e₁ with ⟨_, _⟩ | ⟨y₁, t₂, s₂⟩
      · simp [TraceEnd.after] at he
      simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨hty, hlr, rfl⟩ := leaveCall_ret_inv hl
      exact ⟨vs, t₁, s₁, t₂, _, hr, hty, hlr, rfl, rfl⟩
  · simp at he
  · simp at he

/-- A completed exchange of a marked call waiting inside its frame, with
values of its call's result types that leave the frame's result places, is
a path of the call that returns them. -/
theorem framedCall_of_exchange {n : Nat} {name : Name} {ts : List d.Ty} {as : List (List Attr)}
    {slots : List (Option (DVal d))} {rs : List d.Ty} {phase : CallBoundary d} {s s₁ s₂ : TraceState N w}
    {vs ws : List (DVal d)} {left : Nat} {t₁ t₂ : List (Step A)}
    (hx : (AtExchange (respond M name ts (requestedResults rs slots)) (fun k => enter respond M k)
      n phase).run s (.ok (.ok (.ret (vs, left)), t₁, s₁)))
    (hty : vs.map (·.1) = requestedResults rs slots)
    (hl : leaveResults (m := TraceM (Step A) (TraceState N w)) as slots (fillSlots slots vs) s₁
      (.ok (ws, t₂, s₂))) :
    (framedCall respond M n name ts as slots rs phase).run s
      (.ok (.ok (.ret (ws, left)), t₁ ++ t₂, { s₂ with mem := s₂.mem.exit })) := by
  refine ⟨.ok (.ok (.ret (ws, left)), t₁ ++ t₂, s₂), ?_, rfl⟩
  refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (vs, left), t₁, s₁, .ok (.ok (.ret (ws, left)), t₂, s₂),
    hx, ?_, rfl⟩)
  simp only [leaveCall, hty, ite_true]
  exact (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨ws, t₂, s₂, _, hl, (TraceM.run_except_pure _ _ _).2 rfl,
    by simp [TraceEnd.after]⟩)

/-- A marked call waiting inside its frame that returns values of its op's
results' types is a chain of moves to its caller's frame: a `frameBack` for
each callback that returns, then the world's `frameFinish`. -/
theorem framed_moves {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
    {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))} :
    ∀ n phase s ws left t after,
      (framedCall respond M n name ts as slots (returnTypes o.op) phase).run s
        (.ok (.ok (.ret (ws, left)), t, after)) →
      ws.map (·.1) = returnTypes o.op → (o.results.map (·.1)).length = ws.length →
      ∃ H, CCfg.Moves respond M (.framed f env o os name ts as slots phase s)
        (.run f ((o.results.map (·.1)).zip ws ++ env) os after) t H := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro phase s ws left t after h hty hlen
    obtain ⟨vs, t₁, s₁, t₂, s₂, hx, hvs, hl, rfl, rfl⟩ := framedCall_ret_inv h
    have hc := (completed_iff _ _ (by trivial)).1 hx
    generalize hE : (.ok (.ok (.ret (vs, left)), t₁, s₁) : CompletedEnd d (Step A) (TraceState N w)) = E
      at hc
    cases hc with
    | fault => cases hE
    | bodyUB => cases hE
    | finish hr =>
      cases hE
      exact ⟨_, .single (.frameFinish hr hvs hl hty hlen)⟩
    | @resume m target args t₀ before vs₀ k u after₀ out hr hen hrest =>
      obtain ⟨mt₁, he₁, rfl⟩ := after_ret hE
      obtain ⟨mt₂, rfl, rfl⟩ := after_ret he₁.symm
      obtain ⟨H, hm⟩ := ih (min k m) (by omega) _ _ _ _ _ _ (framedCall_of_exchange hrest hvs hl) hty hlen
      exact ⟨_, by simpa only [List.append_assoc] using CCfg.Moves.cons (.frameBack hr hen) hm⟩

/-- A step of a frame to the next program point is a chain of moves. -/
theorem Next.moves {c c₁ : TCfg d N w} {u : List (Step A)} {F : Nat} (h : Next respond M c c₁ u F) :
    ∃ H, CCfg.Moves respond M (.run c.f c.env c.os c.s) (.run c₁.f c₁.env c₁.os c₁.s) u H := by
  cases h with
  | denote reg args nonterm callee op len => exact ⟨_, .single (.denote reg args nonterm callee op len)⟩
  | goto reg args nonterm os callee op jump => exact ⟨_, .single (.goto reg args nonterm os op jump callee)⟩
  | @returned f env next o os s before after args n k sym ts vals selected budget left vs t
      reg hargs nonterm calls disp hty bind =>
    obtain ⟨hlen, rfl⟩ := Env.bind_inv bind
    have hc0 := calls.at 0
    cases hg : M.func? sym with
    | some g =>
      rw [dispatch_func respond M hg] at disp
      exact ⟨_, .single (.ret reg hargs nonterm hc0 hg disp hty hlen)⟩
    | none =>
      by_cases hd : M.declares sym ts (returnTypes o.op) = true
      · by_cases hmk : ∃ e, M.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e ∧ e.marked = true
        · obtain ⟨e, he, hmk⟩ := hmk
          rcases dispatch_marked_inv respond M hg hd he hmk disp with ⟨_, _, h⟩ |
            ⟨slots, t₁, s₁, args', t₂, s₂, E', hs, ha, hx, hE⟩
          · cases h
          obtain ⟨mt, rfl, rfl⟩ := after_ret hE
          obtain ⟨H, hm⟩ := framed_moves (f := f) (env := env) (os := os) _ _ _ _ _ _ _ hx hty hlen
          exact ⟨_, by simpa only [List.append_assoc] using
            CCfg.Moves.cons (.frame reg hargs nonterm hc0 hg hd he hmk hs ha) hm⟩
        · have hm : ∀ e, M.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e → e.marked = false :=
            fun e he => by simpa using fun h => hmk ⟨e, he, h⟩
          rw [dispatch_decl respond M hg hd hm] at disp
          obtain ⟨H, hm'⟩ := exchange_moves (f := f) (env := env) (os := os) _ _ _ _ _ _ _ disp hty hlen
          exact ⟨_, .cons (.request reg hargs nonterm hc0 hg hd hm) hm'⟩
      · simp only [dispatch, hg, hd, Bool.false_eq_true, ite_false] at disp
        cases (TraceM.run_liftExcept _ _ _).1 disp

end Koan.CallInteraction
