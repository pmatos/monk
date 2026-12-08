import Koan.Execution.CallbackHalf

/-!
# The first move of a callback run's path

Each path of a configuration that runs out of fuel goes on by a first move
(`CCfg.exh_succ`), unless it is a frame with at most one step of fuel:

* a move of at most two steps of fuel, after which the rest runs out of fuel
  at as many steps fewer; a response of the world takes none;
* or a function that the configuration calls returns (`CCfg.Calls`), after
  which the rest (`CCfg.after`) runs out of fuel at the steps it leaves. A
  frame calls the callee of its first op, and a waiting declaration a function
  that the world calls back.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- The configuration after the function that `c` calls returns the values
`vs` in the traced state `s₁`: a caller's results bound, or a declaration
waiting for the world's response to them. -/
def CCfg.after (c : CCfg d N w) (vs : List (DVal d)) (s₁ : TraceState N w) : CCfg d N w :=
  match c with
  | .run f env (o :: os) _ => .run f ((o.results.map (·.1)).zip vs ++ env) os s₁
  | .run f env [] s => .run f env [] s
  | .wait f env o os name ts _ _ => .wait f env o os name ts (.returned vs) s₁

/-- The configuration calls the function `g` with the values `vs` from the
traced state `s₁`, after `δ` steps of fuel of its own and the acts `t₀`: its
first op does, or the world's response to its declaration calls back. -/
inductive CCfg.Calls : CCfg d N w → Nat → List (Step A) → TraceState N w → Func d → List (DVal d) → Prop
  | call {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
      {s s₁ : TraceState N w} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
      {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} {g : Func d} :
      o.ownsCoreRegion = false → env.operands (sig o.op) o.operands = .ok args →
      isTerminator o.op = false → Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ →
      M.func? sym = some g → CCfg.Calls (.run f env (o :: os) s) δ t₀ s₁ g cargs.toDVals
  | callback {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {phase : CallBoundary d} {s s₁ : TraceState N w} {g : Func d}
      {vs : List (DVal d)} {t₀ : List (Step A)} :
      respond M name ts (returnTypes o.op) phase s (.ok (.invoke g vs, t₀, s₁)) →
      CCfg.Calls (.wait f env o os name ts phase s) 0 t₀ s₁ g vs

variable {respond M}

/-- A configuration that calls a function enters it by a move. -/
theorem CCfg.Calls.enter {c : CCfg d N w} {δ : Nat} {t₀ : List (Step A)} {s₁ : TraceState N w}
    {g : Func d} {vs : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (h : c.Calls respond M δ t₀ s₁ g vs) (hen : g.enter vs = .ok (body, genv)) :
    CCfg.Move respond M c (.run g genv body { s₁ with mem := s₁.mem.enter }) t₀ (δ + 1 - c.pend) := by
  cases h with
  | call hreg hargs hT hc hg => exact .enter hreg hargs hT hc hg hen
  | callback hr => exact .callback hr hen

/-- A resumed caller that is not stuck binds the results and goes on. -/
theorem resume_ret_inv {n k : Nat} {f : Func d} {env : Env d} {o : Operation d}
    {os : List (Operation d)} {name : Name} {vs : List (DVal d)} {s : TraceState N w}
    {e : CompletedEnd d (Step A) (TraceState N w)} (hne : e.NotStuck)
    (h : (resume respond M n f env o os name (.ret (vs, k))).run s e) :
    vs.map (·.1) = returnTypes o.op ∧ (o.results.map (·.1)).length = vs.length ∧
      (program respond M (min k n) f ((o.results.map (·.1)).zip vs ++ env) os).run s e := by
  by_cases hty : vs.map (·.1) = returnTypes o.op
  · by_cases hlen : (o.results.map (·.1)).length = vs.length
    · rw [resume_ret respond M _ _ f env _ o os name vs hty (Env.bind_ok _ _ hlen)] at h
      exact ⟨hty, hlen, h⟩
    · simp only [resume, hty, ite_true] at h
      obtain ⟨env', hb, -⟩ := (TraceM.run_liftExcept_bind hne).1 h
      simp only [Env.bind, hlen, ite_false] at hb
      cases hb
  · simp only [resume, hty, ite_false] at h
    split at h <;> cases (TraceM.run_liftExcept _ _ _).1 h <;> exact absurd rfl (hne _ _ _)

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DecidableEq N]
  [DialectDenote d (TraceM (Step A) (TraceState N w))] in
/-- A path that runs out of fuel after a marked trace is one after the rest
of it. -/
theorem after_exh {e : CompletedEnd d (Step A) (TraceState N w)} {t mt : List (Step A)}
    {s₁ : TraceState N w} (h : (.ok (.ok .fuelExhausted, mt, s₁) : CompletedEnd d _ _) = e.after t) :
    ∃ mt₁, e = .ok (.ok .fuelExhausted, mt₁, s₁) ∧ mt = t ++ mt₁ := by
  rcases e with ⟨_, _⟩ | ⟨y, t', s'⟩
  · cases h
  simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨t', rfl, rfl⟩

/-- An entry that runs out of fuel enters a body that does. -/
theorem enter_exh_inv [HooksDefault d (TraceM (Step A) (TraceState N w))] {n : Nat} {g : Func d} {vs : List (DVal d)} {s s₁ : TraceState N w}
    {mt : List (Step A)} (h : (enter respond M n g vs).run s (.ok (.ok .fuelExhausted, mt, s₁))) :
    ∃ body genv, g.enter vs = .ok (body, genv) ∧
      (CCfg.run g genv body { s with mem := s.mem.enter }).exh respond M n mt := by
  obtain ⟨body, genv, e, hen, hp, he⟩ := (enter_iff respond (TraceEnd.notStuck_ok _ _ _)).1 h
  rcases e with ⟨_, _⟩ | ⟨y, t, s'⟩
  · cases he
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, -⟩ := he
  exact ⟨body, genv, hen, s', hp⟩

/-- Each path of a configuration that runs out of fuel goes on by a move of
at most two steps of fuel, then runs out of fuel at as many steps fewer; or
the configuration calls a function, which returns, after which the rest runs
out of fuel; or it is a frame with at most one step of fuel. -/
theorem CCfg.exh_succ [HooksDefault d (TraceM (Step A) (TraceState N w))] (hU : M.Unmarked)
    {c : CCfg d N w} {n : Nat} {mt : List (Step A)} (h : c.exh respond M n mt) :
    (∃ c₁ t mt₁ F, CCfg.Move respond M c c₁ t F ∧ F ≤ 2 ∧ F ≤ n ∧
      c₁.exh respond M (n - F) mt₁ ∧ mt = t ++ mt₁) ∨
    (∃ δ t₀ s₁ g vs, c.Calls respond M δ t₀ s₁ g vs ∧ δ < n ∧ ∃ ret k t s₂ mt₁,
      (CallInteraction.enter respond M (n + c.pend - 1 - δ) g vs).run s₁
        (.ok (.ok (.ret (ret, k)), t, s₂)) ∧
      (∀ U k', (CallInteraction.enter respond M U g vs).run s₁ (.ok (.ok (.ret (ret, k')), t, s₂)) →
        CCfg.Move respond M c (c.after ret s₂) (t₀ ++ t) (U + δ + 1)) ∧
      (c.after ret s₂).exh respond M (min k (n - 1 - δ)) mt₁ ∧ mt = t₀ ++ t ++ mt₁) ∨
    (c.pend = 0 ∧ n ≤ 1) := by
  obtain ⟨s₁, h⟩ := h
  cases c with
  | run f env os s =>
    simp only [CCfg.body, CCfg.state] at h
    match n, os, h with
    | 0, _, _ => exact .inr (.inr ⟨rfl, by omega⟩)
    | n + 1, [], h =>
      rw [program, Func.runOps] at h
      cases (TraceM.run_liftExcept _ _ _).1 h
    | n + 1, o :: os, h =>
      have hh := (head_iff respond (TraceEnd.notStuck_ok _ _ _)).1 h
      generalize hE : (Except.ok (Except.ok Result.fuelExhausted, mt, s₁) :
        CompletedEnd d (Step A) (TraceState N w)) = E at hh
      cases hh with
      | exitUB => cases hE
      | ret => cases hE
      | tailFault => cases hE
      | denoteUB => cases hE
      | tailExhausted _ _ _ _ _ hn => exact .inr (.inr ⟨rfl, by omega⟩)
      | goto hreg hargs hT hos hc hx hj hr =>
        obtain ⟨mt₁, rfl, rfl⟩ := after_exh hE
        exact .inl ⟨_, _, mt₁, 1, .goto hreg hargs hT hos hx hj hc, by omega, by omega, ⟨s₁, hr⟩, rfl⟩
      | denote hreg hargs hT hc hx hlen hr =>
        obtain ⟨mt₁, rfl, rfl⟩ := after_exh hE
        exact .inl ⟨_, _, mt₁, 1, .denote hreg hargs hT hc hx hlen, by omega, by omega, ⟨s₁, hr⟩, rfl⟩
      | @tail _ _ _ _ k _ _ _ _ _ _ hreg hargs hT hos hc hg hgr hen hx =>
        obtain ⟨mt₁, rfl, rfl⟩ := after_exh hE
        have hle := hc.le
        have hc₀ := hc.at 0
        rw [Nat.zero_add] at hc₀
        obtain ⟨e₁, h₁, he₁⟩ := (TraceM.run_inTail _ _ _).1 hx
        rcases e₁ with ⟨_, _⟩ | ⟨y, t₁, s₂⟩
        · cases he₁
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at he₁
        obtain ⟨rfl, rfl, -⟩ := he₁
        refine .inl ⟨_, _, _, n - k + 1, .tail hreg hargs hT hos hc₀ hg hgr hen, by omega, by omega, ?_, rfl⟩
        rw [show n + 1 - (n - k + 1) = k by omega]
        exact ⟨s₂, h₁⟩
      | call hreg hargs hT _ hcall =>
        cases hcall with
        | fault => cases hE
        | exhausted _ hn => exact .inr (.inr ⟨rfl, by omega⟩)
        | @invoke sym ts vals k t₀ s' out hc hx =>
          obtain ⟨mt₂, rfl, rfl⟩ := after_exh hE
          have hle := hc.le
          have hc₀ := hc.at 0
          rw [Nat.zero_add] at hc₀
          cases hg : M.func? sym with
          | some g =>
            rw [dispatch_func respond M hg] at hx
            rcases (TraceM.run_except_bind _ _ _ _).1 hx with
              ⟨a, t, s₂, e', hen, hr, he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
            · obtain ⟨mt₁, rfl, rfl⟩ := after_exh he
              cases a with
              | fuelExhausted =>
                cases (TraceM.run_except_pure _ _ _).1 hr
                obtain ⟨body, genv, hen, hb⟩ := enter_exh_inv hen
                refine .inl ⟨_, _, t, n - k + 1, .enter hreg hargs hT hc₀ hg hen, by omega, by omega, ?_,
                  by simp⟩
                rw [show n + 1 - (n - k + 1) = k by omega]
                exact hb
              | ret p =>
                obtain ⟨vs, j⟩ := p
                obtain ⟨hty, hlen, hp⟩ := resume_ret_inv (TraceEnd.notStuck_ok _ _ _) hr
                refine .inr (.inl ⟨n - k, t₀, s', g, _, .call hreg hargs hT hc₀ hg, by omega, vs, j, t, s₂,
                  mt₁, ?_, fun U k' hU => .ret hreg hargs hT hc₀ hg hU hty hlen, ⟨s₁, ?_⟩,
                  (List.append_assoc _ _ _).symm⟩)
                · rw [show n + 1 + CCfg.pend (.run f env (o :: os) s) - 1 - (n - k) = k by
                    simp only [CCfg.pend]; omega]
                  exact hen
                · rw [show n + 1 - 1 - (n - k) = k by omega]
                  exact hp
            · cases he
            · cases he
          | none =>
            by_cases hd : M.declares sym ts (returnTypes o.op) = true
            · rw [dispatch_decl respond M hU hg hd] at hx
              refine .inl ⟨_, _, mt₂, n - k + 1, .request hreg hargs hT hc₀ hg hd, by omega, by omega, ?_, rfl⟩
              rw [show n + 1 - (n - k + 1) = k by omega]
              exact ⟨s₁, hx⟩
            · simp only [dispatch, hg, hd, Bool.false_eq_true, ite_false] at hx
              obtain ⟨_, hs, _⟩ := (TraceM.run_liftExcept_bind (TraceEnd.notStuck_ok _ _ _)).1 hx
              cases hs
  | wait f env o os name ts phase s =>
    simp only [CCfg.body, CCfg.state] at h
    rw [exchange.eq_def, bind_assoc] at h
    rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨r, t, s', e', hr, hx, he⟩ | ⟨_, _, -, he⟩
    · obtain ⟨mt₂, rfl, rfl⟩ := after_exh he
      cases r with
      | finish vs =>
        rw [pure_bind] at hx
        obtain ⟨hty, hlen, hp⟩ := resume_ret_inv (TraceEnd.notStuck_ok _ _ _) hx
        rw [Nat.min_self] at hp
        exact .inl ⟨_, t, mt₂, 0, .finish hr hty hlen, by omega, by omega, ⟨s₁, hp⟩, rfl⟩
      | invoke g vs =>
        simp only [bind_assoc] at hx
        rcases (TraceM.run_except_bind _ _ _ _).1 hx with
          ⟨a, t', s₂, e', hen, hr', he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
        · obtain ⟨mt₁, rfl, rfl⟩ := after_exh he
          cases a with
          | fuelExhausted =>
            rw [pure_bind] at hr'
            cases (TraceM.run_except_pure _ _ _).1 hr'
            obtain ⟨body, genv, hen, hb⟩ := enter_exh_inv hen
            exact .inl ⟨_, t, t', 0, .callback hr hen, by omega, by omega, hb, by simp⟩
          | ret p =>
            obtain ⟨ret, j⟩ := p
            cases n with
            | zero => exact absurd hen (enter_zero respond M)
            | succ m =>
              refine .inr (.inl ⟨0, t, s', g, vs, .callback hr, by omega, ret, j, t', s₂, mt₁, hen,
                fun U k' hU => .back hr hU, ⟨s₁, ?_⟩, (List.append_assoc _ _ _).symm⟩)
              replace hr' : (exchange (respond M name ts (returnTypes o.op)) (m + 1)
                  (fun k _ => CallInteraction.enter respond M k) (min j m) (by omega) (.returned ret) >>=
                    resume respond M (m + 1) f env o os name).run s₂ (.ok (.ok .fuelExhausted, mt₁, s₁)) := hr'
              rw [exchange_bound] at hr'
              exact (wait_exh_resume respond M (min j m) (m + 1) (by omega) f env o os name ts _).1 hr'
        · cases he
        · cases he
    · cases he

end Koan.CallInteraction
