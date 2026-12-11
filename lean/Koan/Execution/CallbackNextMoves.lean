import Koan.Execution.CallbackChain
import Koan.Execution.CallbackControl

/-!
# A step to the next program point is a chain of moves

`Keeps` selects a source continuation as a `Next`: an op by its own rule, a
jump, or a whole call that returns, the dispatched body or the exchange
with the world included. The source's branch is made of moves, so each
`Next` is unfolded into a chain of them (`Next.moves`). A call of a
function of the module that returns is one `ret` move. A call of a
declaration is its `request`, then a `back` for each callback that
returns, then the world's `finish` (`exchange_moves`).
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
theorem exchange_moves [HooksDefault d (TraceM (Step A) (TraceState N w))]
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

/-- A step of a frame to the next program point is a chain of moves. -/
theorem Next.moves [HooksDefault d (TraceM (Step A) (TraceState N w))] (hU : M.Unmarked)
    {c c₁ : TCfg d N w} {u : List (Step A)} {F : Nat} (h : Next respond M c c₁ u F) :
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
      · rw [dispatch_decl respond M hU hg hd] at disp
        obtain ⟨H, hm⟩ := exchange_moves (f := f) (env := env) (os := os) _ _ _ _ _ _ _ disp hty hlen
        exact ⟨_, .cons (.request reg hargs nonterm hc0 hg hd) hm⟩
      · simp only [dispatch, hg, hd, Bool.false_eq_true, ite_false] at disp
        cases (TraceM.run_liftExcept _ _ _).1 disp

end Koan.CallInteraction
