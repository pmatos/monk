import Koan.Execution.CallbackSilent
import Koan.Execution.ExternalCallPaths

/-!
# The fuel of a callback run that returns

Let `W` exceed the length of every chain of calls of the module by at least
two (`Module.exists_callBound`). A function that returns spends at most `W`
steps of fuel on each step it shows (`enter_ret_le`), its callbacks included.
The world's response takes no fuel, and the function it calls back is a call
like any other. It is the converse of `enter_paced`, which bounds the steps
by the fuel.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d} {W : Nat}

/-- A path that returns after a marked trace is one that returns after the
rest of it. -/
theorem after_ret {V σ : Type} {e : TraceEnd (Step A) σ (Except Stuck (Result V))} {t mt : List (Step A)}
    {v : V} {s₁ : σ} (h : (.ok (.ok (.ret v), mt, s₁) : TraceEnd _ _ _) = e.after t) :
    ∃ mt₁, e = .ok (.ok (.ret v), mt₁, s₁) ∧ mt = t ++ mt₁ := by
  rcases e with ⟨_, _⟩ | ⟨y, t', s'⟩
  · cases h
  simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨t', rfl, rfl⟩

/-- A frame that returns runs a body that does, after one of its entries:
with the same steps left and, when the places of a call show no step, a
marked trace of as many steps. -/
theorem enter_ret_inv (hooks : HooksNoStep A (TraceState N w) d) {n : Nat} {g : Func d}
    {vs ret : List (DVal d)} {k : Nat} {s s₁ : TraceState N w}
    {t : List (Step A)} (h : (enter respond M n g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁))) :
    ∃ body genv args' s₂ vs₃ t₃ s₃, g.enter vs = .ok (body, genv) ∧
      (program respond M n g (g.bindParams args') body).run s₂ (.ok (.ok (.ret (vs₃, k)), t₃, s₃)) ∧
      Step.ticks t = Step.ticks t₃ := by
  obtain ⟨⟨body, genv⟩, hen, hb⟩ := (Func.callWith_traceRun (TraceEnd.notStuck_ok _ _ _)).1 h
  obtain ⟨args', s₂, vs₃, t₃, s₃, hr, ht⟩ := Func.callBody_ret_ticks hooks hb
  exact ⟨body, genv, args', s₂, vs₃, t₃, s₃, hen, hr, ht⟩

/-- An exchange with the world spends at most `W` steps of fuel on each step
it shows after its first response's, when the functions it calls back do. -/
theorem exchange_ret_le (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond)
    {name : Name} {ts rs : List d.Ty} (limit : Nat)
    (ent : ∀ n, n ≤ limit → ∀ g vs s ret k t s₁,
      (enter respond M n g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁)) → n ≤ k + W * Step.ticks t) :
    ∀ n, n ≤ limit → ∀ phase s ret k t s₁,
      (exchange (respond M name ts rs) n (fun k _ => enter respond M k) n (Nat.le_refl _) phase).run s
        (.ok (.ok (.ret (ret, k)), t, s₁)) → n + W * phase.ticks ≤ k + W * Step.ticks t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn phase s ret k t s₁ h
    rw [exchange.eq_def] at h
    rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨r, t₀, s', e', hr, hx, he⟩ | ⟨_, _, -, he⟩
    case inr => cases he
    obtain ⟨t₁, rfl, rfl⟩ := after_ret he
    have ht₀ := hone.response hr
    rw [Step.ticks_append, Nat.mul_add, ht₀]
    cases r with
    | finish vs =>
      cases (TraceM.run_except_pure _ _ _).1 hx
      omega
    | invoke g vs =>
      rcases (TraceM.run_except_bind _ _ _ _).1 hx with
        ⟨a, t₂, s₂, e', hen, hr', he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
      · obtain ⟨t₃, rfl, rfl⟩ := after_ret he
        cases a with
        | fuelExhausted => cases (TraceM.run_except_pure _ _ _).1 hr'
        | ret p =>
          obtain ⟨vals, j⟩ := p
          cases n with
          | zero => cases (TraceM.run_except_pure _ _ _).1 hr'
          | succ m =>
            have hpos := enter_ret_pos hooks hone hen
            have hup : j + Step.ticks t₂ ≤ m + 1 := enter_paced respond M hooks hone _ _ _ _ _ hen
            have hlo := ent _ hn _ _ _ _ _ _ _ hen
            replace hr' : (exchange (respond M name ts rs) (m + 1) (fun k _ => enter respond M k)
              (min j m) (by omega) (.returned vals)).run s₂ (.ok (.ok (.ret (ret, k)), t₃, s₁)) := hr'
            rw [exchange_bound] at hr'
            have := ih (min j m) (by omega) (by omega) _ _ _ _ _ _ hr'
            simp only [CallBoundary.ticks, Nat.mul_zero] at this
            rw [Step.ticks_append, Nat.mul_add]
            omega
      · cases he
      · cases he

/-- A program with callbacks that returns spends at most `W` steps of fuel on
each step it shows, and before the first, only on the chain of calls that its
ops start, when `W` exceeds the length of every chain by at least two. -/
theorem program_ret_le (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond)
    (hW : ∀ os c, M.CallChain os c → c + 2 ≤ W) (n : Nat) :
    ∀ (f : Func d) env os (s : TraceState N w) ret k t s₁,
      (program respond M n f env os).run s (.ok (.ok (.ret (ret, k)), t, s₁)) →
      ∃ c, M.CallChain os c ∧ n + W ≤ k + W * Step.ticks t + c + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have entered : ∀ m, m < n → ∀ g vs s ret k t s₁,
        (enter respond M m g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁)) →
        ∃ body genv c, g.enter vs = .ok (body, genv) ∧ M.CallChain body c ∧
          m + W ≤ k + W * Step.ticks t + c + 1 := fun m hm g vs s ret k t s₁ h => by
      obtain ⟨body, genv, _, _, _, _, _, hen, hp, ht⟩ := enter_ret_inv hooks h
      obtain ⟨c, hc, hle⟩ := ih m hm _ _ _ _ _ _ _ _ hp
      exact ⟨body, genv, c, hen, hc, by rw [ht]; exact hle⟩
    intro f env os s ret k t s₁ h
    match n, os, h with
    | 0, _, h =>
      rw [program, Func.runOps] at h
      cases (TraceM.run_except_pure _ _ _).1 h
    | n + 1, [], h =>
      rw [program, Func.runOps] at h
      cases (TraceM.run_liftExcept _ _ _).1 h
    | n + 1, o :: os, h =>
      have hh := (head_iff respond (TraceEnd.notStuck_ok _ _ _)).1 h
      generalize hE : (Except.ok (Except.ok (Result.ret (ret, k)), t, s₁) :
        CompletedEnd d (Step A) (TraceState N w)) = E at hh
      cases hh with
      | exitUB => cases hE
      | tailFault => cases hE
      | denoteUB => cases hE
      | tailExhausted => cases hE
      | ret _ _ _ _ hc hx =>
        cases hE
        have ht : Step.ticks t = 1 := hone.exit _ _ _ _ hx
        exact ⟨0, .stop (Module.callHead?_noCallee os hc), by rw [ht]; omega⟩
      | goto _ _ _ _ hc hx _ hr =>
        obtain ⟨t₁, rfl, rfl⟩ := after_ret hE
        have ht := hone.exit _ _ _ _ hx
        simp only [TraceEnd.trace] at ht
        obtain ⟨c, hch, hle⟩ := ih n (by omega) _ _ _ _ _ _ _ _ hr
        have := hW _ _ hch
        exact ⟨0, .stop (Module.callHead?_noCallee os hc), by
          rw [Step.ticks_append, Nat.mul_add, ht]; omega⟩
      | denote _ _ _ hc hx _ hr =>
        obtain ⟨t₁, rfl, rfl⟩ := after_ret hE
        have ht := hone.denote _ _ _ _ hx
        simp only [TraceEnd.trace] at ht
        obtain ⟨c, hch, hle⟩ := ih n (by omega) _ _ _ _ _ _ _ _ hr
        have := hW _ _ hch
        exact ⟨0, .stop (Module.callHead?_noCallee os hc), by
          rw [Step.ticks_append, Nat.mul_add, ht]; omega⟩
      | tail _ _ _ _ hc hg _ hen hx =>
        obtain ⟨t₁, rfl, rfl⟩ := after_ret hE
        rcases Func.tailBody_ticks hooks hx with ⟨r, t', he, -⟩ | ⟨args', t₂, s₂, e₁, h₁, ht₂, he⟩
        · cases he
        obtain ⟨t₃, rfl, rfl⟩ := after_ret he
        have hk := hone.tails hc
        obtain ⟨c, hch, hle⟩ := ih _ (by omega) _ _ _ _ _ _ _ _ h₁
        have hz : Step.ticks (t₂ ++ t₃) = Step.ticks t₃ := by rw [Step.ticks_append, ht₂, Nat.zero_add]
        have := hW _ _ hch
        rw [Step.ticks_append, Nat.mul_add, hz]
        cases hc with
        | fixed hc => exact ⟨c + 1, .call (Module.callHead?_call os hc hg hen) hch, by omega⟩
        | picked hc hs =>
          have ht := hone.pick _ _ _ _ _ hs
          simp only [TraceEnd.trace] at ht
          exact ⟨0, .stop (Module.callHead?_picked os hc), by rw [ht]; omega⟩
      | call _ _ _ _ hcall =>
        cases hcall with
        | fault => cases hE
        | exhausted => cases hE
        | @invoke sym ts vals m t₀ s' out hc hx =>
          obtain ⟨t₁, rfl, rfl⟩ := after_ret hE
          have hm := hone.calls hc
          rcases (TraceM.run_except_bind _ _ _ _).1 hx with
            ⟨a, t₂, s₂, e', hd, hr, he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
          case inr.inl => cases he
          case inr.inr => cases he
          obtain ⟨t₃, rfl, rfl⟩ := after_ret he
          cases a with
          | fuelExhausted => cases (TraceM.run_except_pure _ _ _).1 hr
          | ret p =>
            obtain ⟨vs, j⟩ := p
            obtain ⟨-, -, hp⟩ := resume_ret_inv (TraceEnd.notStuck_ok _ _ _) hr
            obtain ⟨cr, hcr, hler⟩ := ih (min j m) (by omega) _ _ _ _ _ _ _ _ hp
            have hWr := hW _ _ hcr
            rw [Step.ticks_append, Step.ticks_append, Nat.mul_add, Nat.mul_add]
            cases hg : M.func? sym with
            | some g =>
              rw [dispatch_func respond M hg] at hd
              have hup : j + Step.ticks t₂ ≤ m := enter_paced respond M hooks hone _ _ _ _ _ hd
              rw [Nat.min_eq_left (by omega)] at hler
              obtain ⟨body, genv, cb, hen, hcb, hleb⟩ := entered m (by omega) _ _ _ _ _ _ _ hd
              have hWb := hW _ _ hcb
              cases hc with
              | fixed hc => exact ⟨cb + 1, .call (Module.callHead?_call os hc hg hen) hcb, by omega⟩
              | picked hc hs =>
                have ht := hone.pick _ _ _ _ _ hs
                simp only [TraceEnd.trace] at ht
                exact ⟨0, .stop (Module.callHead?_picked os hc), by rw [ht]; omega⟩
            | none =>
              by_cases hdec : M.declares sym ts (returnTypes o.op) = true
              · simp only [dispatch, hg, hdec, ite_true] at hd
                obtain ⟨_, _, _, _, _, _, hd, hticks⟩ := CallInteraction.interactCall_ret_ticks hooks hd
                have hj := exchange_left_le _ _ m _ _ _ _ _ _ hd
                rw [Nat.min_eq_left hj] at hler
                have hle := exchange_ret_le (W := W) hooks hone m (fun m' hm' g vs s ret k t s₁ h => by
                  obtain ⟨_, _, c, _, hc, hle⟩ := entered m' (by omega) _ _ _ _ _ _ _ h
                  have := hW _ _ hc
                  omega) m (Nat.le_refl _) _ _ _ _ _ _ hd
                simp only [CallBoundary.ticks, Nat.mul_one] at hle
                rw [← hticks] at hle
                have hos : M.callHead? (o :: os) = none := by
                  cases hc with
                  | fixed hc => exact Module.callHead?_noFunc os hc hg
                  | picked hc => exact Module.callHead?_picked os hc
                refine ⟨0, .stop hos, ?_⟩
                have : n - m ≤ W * Step.ticks t₀ := by
                  cases hc with
                  | fixed => omega
                  | picked _ hs =>
                    have ht := hone.pick _ _ _ _ _ hs
                    simp only [TraceEnd.trace] at ht
                    rw [ht]; omega
                omega
              · simp only [dispatch, hg, hdec, Bool.false_eq_true, ite_false] at hd
                cases (TraceM.run_liftExcept _ _ _).1 hd

/-- A function that is entered and returns spends at most `W` steps of fuel on
each step it shows. -/
theorem enter_ret_le (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond)
    (hW : ∀ os c, M.CallChain os c → c + 2 ≤ W) {n : Nat}
    {g : Func d} {vs ret : List (DVal d)} {k : Nat} {t : List (Step A)} {s s₁ : TraceState N w}
    (h : (enter respond M n g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁))) : n ≤ k + W * Step.ticks t := by
  obtain ⟨_, _, _, _, _, _, _, -, hp, ht⟩ := enter_ret_inv hooks h
  obtain ⟨c, hc, hle⟩ := program_ret_le hooks hone hW n _ _ _ _ _ _ _ _ hp
  have := hW _ _ hc
  rw [ht]
  omega

end Koan.CallInteraction
