import Koan.Execution.CallbackHalf
import Koan.Execution.CallbackFrameRuns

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
  | .framed f env o os name ts as slots _ _ => .framed f env o os name ts as slots (.returned vs) s₁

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
  | frameCallback {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
      {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))} {phase : CallBoundary d}
      {s s₁ : TraceState N w} {g : Func d} {vs : List (DVal d)} {t₀ : List (Step A)} :
      respond M name ts (requestedResults (returnTypes o.op) slots) phase s (.ok (.invoke g vs, t₀, s₁)) →
      CCfg.Calls (.framed f env o os name ts as slots phase s) 0 t₀ s₁ g vs

variable {respond M}

/-- A configuration that calls a function enters it by a move. -/
theorem CCfg.Calls.enter {c : CCfg d N w} {δ : Nat} {t₀ : List (Step A)} {s₁ : TraceState N w}
    {g : Func d} {vs : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    {t₁ : List (Step A)} {s₂ : TraceState N w} {env₁ : Env d}
    (h : c.Calls respond M δ t₀ s₁ g vs) (hen : g.enter vs = .ok (body, genv))
    (hE : Func.TEnters (Step A) g vs s₁ t₁ s₂ env₁) :
    CCfg.Move respond M c (.run g env₁ body s₂) (t₀ ++ t₁) (δ + 1 - c.pend) := by
  cases h with
  | call hreg hargs hT hc hg => exact .enter hreg hargs hT hc hg hen hE
  | callback hr => exact .callback hr hen hE
  | frameCallback hr => exact .frameCallback hr hen hE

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

/-- An entry that runs out of fuel enters a body that does, after one of its
entries. -/
theorem enter_exh_inv {n : Nat} {g : Func d} {vs : List (DVal d)} {s s₁ : TraceState N w}
    {mt : List (Step A)} (h : (enter respond M n g vs).run s (.ok (.ok .fuelExhausted, mt, s₁))) :
    ∃ body genv t s₂ env mt₁, g.enter vs = .ok (body, genv) ∧
      Func.TEnters (Step A) g vs s t s₂ env ∧
      (CCfg.run g env body s₂).exh respond M n mt₁ ∧ mt = t ++ mt₁ := by
  obtain ⟨body, genv, t, s₂, env, mt₁, s₃, hen, hE, hp, rfl, -⟩ := (enter_exh_iff respond).1 h
  exact ⟨body, genv, t, s₂, env, mt₁, hen, hE, ⟨s₃, hp⟩, rfl⟩

/-- Each path of a configuration that runs out of fuel goes on by a move of
at most two steps of fuel, then runs out of fuel at as many steps fewer; or
the configuration calls a function, which returns, after which the rest runs
out of fuel; or it is a frame with at most one step of fuel. -/
theorem CCfg.exh_succ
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
        obtain ⟨t₁, s₂, env₁, mt₂, hTE, h₁, rfl⟩ := Func.tailBody_exh_iff.1 hx
        refine .inl ⟨_, _, _, n - k + 1, .tail hreg hargs hT hos hc₀ hg hgr hen hTE, by omega, by omega, ?_,
          (List.append_assoc _ _ _).symm⟩
        rw [show n + 1 - (n - k + 1) = k by omega]
        exact ⟨_, h₁⟩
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
                obtain ⟨body, genv, t₁, s₃, env₁, mt₃, hgen, hEn, hb, rfl⟩ := enter_exh_inv hen
                refine .inl ⟨_, _, mt₃, n - k + 1, .enter hreg hargs hT hc₀ hg hgen hEn, by omega, by omega,
                  ?_, by simp⟩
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
            · by_cases hmk : ∃ e, M.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e ∧ e.marked = true
              · obtain ⟨e, he, hm⟩ := hmk
                obtain ⟨slots, t₁, s₂, args', t₂, s₃, E', hs, ha, hf, hE'⟩ :=
                  dispatch_marked_bind_inv respond M hg hd he hm hx (fun _ _ h => nomatch h)
                obtain ⟨mt₃, rfl, rfl⟩ := after_exh hE'
                refine .inl ⟨_, _, mt₃, n - k + 1, .frame hreg hargs hT hc₀ hg hd he hm hs ha, by omega, by omega,
                  ?_, by simp [List.append_assoc]⟩
                rw [show n + 1 - (n - k + 1) = k by omega]
                exact ⟨s₁, hf⟩
              have hm : ∀ e, M.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e → e.marked = false := fun e he => by
                cases h : e.marked
                · rfl
                · exact absurd ⟨e, he, h⟩ hmk
              rw [dispatch_decl respond M hg hd hm] at hx
              refine .inl ⟨_, _, mt₂, n - k + 1, .request hreg hargs hT hc₀ hg hd hm, by omega, by omega, ?_, rfl⟩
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
            obtain ⟨body, genv, t₁, s₃, env₁, mt₃, hgen, hEn, hb, rfl⟩ := enter_exh_inv hen
            exact .inl ⟨_, _, mt₃, 0, .callback hr hgen hEn, by omega, by omega, hb, by simp⟩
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

  | framed f env o os name ts as slots phase s =>
    simp only [CCfg.body, CCfg.state] at h
    rcases framedCall_exh_inv respond M (k := resume respond M n f env o os name) rfl h with
      ⟨vs, t, s₂, ws, t', s₃, mt', hr, hty, hl, hp, rfl⟩ | ⟨g, vs, t, s₂, t', s₃, hr, hen, rfl⟩ |
      ⟨g, vs, t, s₂, ret, j, t', s₃, hr, hen, h0 | ⟨m, mt', rfl, hrest, rfl⟩⟩
    · obtain ⟨hty', hlen, hp⟩ := resume_ret_inv (TraceEnd.notStuck_ok _ _ _) hp
      rw [Nat.min_self] at hp
      exact .inl ⟨_, t ++ t', mt', 0, .frameFinish hr hty hl hty' hlen, by omega, by omega, ⟨s₁, hp⟩, rfl⟩
    · obtain ⟨body, genv, t₁, s₄, env₁, mt₃, hgen, hEn, hb, rfl⟩ := enter_exh_inv hen
      exact .inl ⟨_, _, mt₃, 0, .frameCallback hr hgen hEn, by omega, by omega, hb, by simp⟩
    · subst h0
      exact absurd hen (enter_zero respond M)
    · refine .inr (.inl ⟨0, t, s₂, g, vs, .frameCallback hr, by omega, ret, j, t', s₃, mt', hen,
        fun U k' hU => .frameBack hr hU, ⟨s₁, ?_⟩, rfl⟩)
      exact (framed_resume respond M (min j m) (m + 1) (by omega) f env o os name ts as slots _).1 hrest

end Koan.CallInteraction
