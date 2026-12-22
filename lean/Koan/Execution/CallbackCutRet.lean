import Koan.Execution.CallbackCutExchange

/-!
# Cutting a callback run that returns

A return of a program with callbacks, cut to a smaller budget, returns there
with as many fewer steps left, or runs out of fuel after a prefix of its
marked trace that shows enough steps for the budget (`program_cut_ret`,
`enter_cut_ret`): at most `W` steps of fuel for each, and fewer than `W`
before the first. A path that returns is made of paths that return, so the
proof follows only those, by strong induction on the smaller budget.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d} {W : Nat}

/-- A return of an entered function, cut to a smaller budget, returns with as
many fewer steps left, or runs out of fuel after a prefix of its marked
trace, as its body does: when the places of a call show no step, that
prefix shows as many steps as one of its body's that `Q` holds of. -/
theorem enter_cut_of (hooks : HooksNoStep A (TraceState N w) d) {m j : Nat} {g : Func d}
    {vs : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (hen : g.enter vs = .ok (body, genv)) {Q : List (Step A) → Prop}
    (hprog : ∀ env (s : TraceState N w) ret k t s₁,
      (program respond M (m + j) g env body).run s (.ok (.ok (.ret (ret, k)), t, s₁)) →
      CutRet (program respond M m g env body) j Q s ret k t s₁)
    {s : TraceState N w} {ret : List (DVal d)} {k : Nat} {t : List (Step A)} {s₁ : TraceState N w}
    (h : (enter respond M (m + j) g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁))) :
    CutRet (enter respond M m g vs) j (fun t₀ => ∃ t₁, Step.ticks t₁ = Step.ticks t₀ ∧ Q t₁)
      s ret k t s₁ := by
  have hp := HooksNoStep.places hooks
  obtain ⟨ops, genv', hen', hcp⟩ := (enter_iff respond (TraceEnd.notStuck_ok _ _ _)).1 h
  rw [hen] at hen'
  cases hen'
  generalize hE : (Except.ok (Except.ok (Result.ret (ret, k)), t, s₁) :
    CompletedEnd d (Step A) (TraceState N w)) = E at hcp
  cases hcp with
  | slotUB => cases hE
  | enterUB => cases hE
  | leaveUB => cases hE
  | body hs he hr hne =>
    rename_i e₁
    rcases e₁ with ⟨_, _⟩ | ⟨y, t', s'⟩
    · simp [TraceEnd.after, Except.map] at hE
    · simp only [TraceEnd.after, Except.map, Except.ok.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -, -⟩ := hE
      exact absurd rfl (hne _ _ _)
  | @ret slots t₁ s₂ args' t₂ s₃ vs' k₀ t₃ s₄ ws t₄ s₅ hs he hr hl =>
    simp only [Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at hE
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hE
    rcases hprog _ _ _ _ _ _ hr with ⟨k', rfl, h'⟩ | ⟨t₀, s₀, hp₀, h', hq⟩
    · exact .inl ⟨k', rfl, (enter_iff respond (TraceEnd.notStuck_ok _ _ _)).2 ⟨_, _, hen, .ret hs he h' hl⟩⟩
    · have h₁ := hp.1 _ _ _ _ hs
      have h₂ := hp.2.1 _ _ _ _ he
      simp only [TraceEnd.trace] at h₁ h₂
      refine .inr ⟨t₁ ++ t₂ ++ t₀, _, ?_, (enter_exh_iff respond).2 ⟨_, _, _, _, _, _, _, hen,
        ⟨slots, t₁, s₂, args', t₂, hs, he, rfl, rfl⟩, h', rfl, rfl⟩, t₀, ?_, hq⟩
      · rw [List.append_assoc]
        exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2
          (hp₀.trans (List.prefix_append _ _)))
      · simp only [Step.ticks_append, h₁, h₂, Nat.zero_add]

/-- A return of a program with callbacks, cut to a smaller budget, returns
with as many fewer steps left, or runs out of fuel after a prefix of its
marked trace, having spent at most `W` steps of fuel on each step it shows
and on the chain of calls that its ops start. -/
theorem program_cut_ret (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond)
    (hW : ∀ os c, M.CallChain os c → c + 2 ≤ W) (hU : M.Unmarked) (n : Nat) :
    ∀ j (f : Func d) env os (s : TraceState N w) ret k t s₁,
      (program respond M (n + j) f env os).run s (.ok (.ok (.ret (ret, k)), t, s₁)) →
      CutRet (program respond M n f env os) j
        (fun t₀ => ∃ c, M.CallChain os c ∧ n ≤ W * Step.ticks t₀ + c) s ret k t s₁ := by
  have hW₂ : 2 ≤ W := by have := hW [] 0 (.stop rfl); omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have entered : ∀ m, m < n → ∀ j g vs s ret k t s₁,
        (enter respond M (m + j) g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁)) →
        CutRet (enter respond M m g vs) j (fun t₀ => ∃ body genv c, g.enter vs = .ok (body, genv) ∧
          M.CallChain body c ∧ m ≤ W * Step.ticks t₀ + c) s ret k t s₁ := fun m hm j g vs s ret k t s₁ h => by
      obtain ⟨body, genv, hen⟩ := enter_ok respond (TraceEnd.notStuck_ok _ _ _) h
      exact (enter_cut_of hooks hen (fun _ _ _ _ _ _ hp => ih m hm _ _ _ _ _ _ _ _ _ hp) h).imp id
        fun ⟨t₀, s₀, hp, h', t₁, ht, c, hc, hb⟩ => ⟨t₀, s₀, hp, h', body, genv, c, hen, hc, by
          rw [← ht]; exact hb⟩
    intro j f env os s ret k t s₁ h
    match n, os, h with
    | 0, os, h =>
      obtain ⟨c, hc, -⟩ := program_ret_le hooks hone hW hU _ _ _ _ _ _ _ _ _ h
      refine .inr ⟨[], s, List.nil_prefix, ?_, c, hc, Nat.zero_le _⟩
      rw [program, Func.runOps]
      exact (TraceM.run_except_pure _ _ _).2 rfl
    | n + 1, [], h =>
      rw [Nat.add_right_comm, program, Func.runOps] at h
      cases (TraceM.run_liftExcept _ _ _).1 h
    | n + 1, o :: os, h =>
      rw [Nat.add_right_comm] at h
      have mk : ∀ {e : CompletedEnd d (Step A) (TraceState N w)}, e.NotStuck →
          Head respond M n f env o os s e → (program respond M (n + 1) f env (o :: os)).run s e :=
        fun hne h => (head_iff respond hne).2 h
      -- One op that shows its step, then the rest.
      have step : ∀ {f' : Func d} {env' : Env d} {os' : List (Operation d)} {s' : TraceState N w}
          {t₀ t₁ : List (Step A)}, M.callHead? (o :: os) = none → Step.ticks t₀ = 1 →
          (∀ {e : CompletedEnd d (Step A) (TraceState N w)}, (program respond M n f' env' os').run s' e →
            Head respond M n f env o os s (e.after t₀)) →
          (program respond M (n + j) f' env' os').run s' (.ok (.ok (.ret (ret, k)), t₁, s₁)) →
          CutRet (program respond M (n + 1) f env (o :: os)) j
            (fun t₀ => ∃ c, M.CallChain (o :: os) c ∧ n + 1 ≤ W * Step.ticks t₀ + c) s ret k (t₀ ++ t₁) s₁ := by
        intro f' env' os' s' t₀ t₁ hos ht put hr
        rcases ih n (by omega) _ _ _ _ _ _ _ _ _ hr with ⟨k', rfl, h'⟩ | ⟨t₂, s₂, hp, h', c, hc, hb⟩
        · exact .inl ⟨k', rfl, mk (TraceEnd.notStuck_ok _ _ _) (put h')⟩
        · have := hW _ _ hc
          exact .inr ⟨t₀ ++ t₂, s₂, (List.prefix_append_right_inj _).2 hp,
            mk (TraceEnd.notStuck_ok _ _ _) (put h'), 0, .stop hos, by
              rw [Step.ticks_append, Nat.mul_add, ht]; omega⟩
      have hh := (head_iff respond (TraceEnd.notStuck_ok _ _ _)).1 h
      generalize hE : (Except.ok (Except.ok (Result.ret (ret, k)), t, s₁) :
        CompletedEnd d (Step A) (TraceState N w)) = E at hh
      cases hh with
      | exitUB => cases hE
      | tailFault => cases hE
      | denoteUB => cases hE
      | tailExhausted => cases hE
      | ret hreg hargs hT hos hc hx hty =>
        cases hE
        exact .inl ⟨n, rfl, mk (TraceEnd.notStuck_ok _ _ _) (.ret hreg hargs hT hos hc hx hty)⟩
      | goto hreg hargs hT hos hc hx hj hr =>
        obtain ⟨t₁, rfl, rfl⟩ := after_ret hE
        exact step (Module.callHead?_noCallee os hc) (hone.exit _ _ _ _ hx)
          (fun h => .goto hreg hargs hT hos hc hx hj h) hr
      | denote hreg hargs hT hc hx hlen hr =>
        obtain ⟨t₁, rfl, rfl⟩ := after_ret hE
        exact step (Module.callHead?_noCallee os hc) (hone.denote _ _ _ _ hx)
          (fun h => .denote hreg hargs hT hc hx hlen h) hr
      | tail hreg hargs hT hos hc hg hgr hen hx =>
        obtain ⟨t₁, rfl, rfl⟩ := after_ret hE
        rcases Func.tailBody_iff.1 hx with ⟨r, t', -, he'⟩ | ⟨args', t₂, s₂, e₁, he', h₁, he''⟩
        · cases he'
        obtain ⟨t₃', rfl, rfl⟩ := after_ret he''
        have ht₂ : Step.ticks t₂ = 0 := by
          simpa [TraceEnd.trace] using (HooksNoStep.places hooks).2.1 _ _ _ _ he'
        rcases hc.down (k := n) (j := j) with ⟨m, rfl, hc'⟩ | ⟨hn, hpc, hs⟩
        · have hm := hone.tails hc'
          rcases ih m (by omega) _ _ _ _ _ _ _ _ _ h₁ with ⟨k', rfl, h'⟩ | ⟨t₃, s₃, hp, h', c, hch, hb⟩
          · exact .inl ⟨k', rfl, mk (TraceEnd.notStuck_ok _ _ _) (.tail hreg hargs hT hos hc' hg hgr hen
              (Func.tailBody_iff.2 (.inr ⟨args', t₂, s₂, _, he', h', rfl⟩)))⟩
          · have := hW _ _ hch
            refine .inr ⟨_ ++ (t₂ ++ t₃), _, (List.prefix_append_right_inj _).2
                ((List.prefix_append_right_inj _).2 hp),
              mk (TraceEnd.notStuck_ok _ _ _) (.tail hreg hargs hT hos hc' hg hgr hen
                (Func.tailBody_iff.2 (.inr ⟨args', t₂, s₂, _, he', h', rfl⟩))), ?_⟩
            dsimp only
            rw [Step.ticks_append, Step.ticks_append, ht₂, Nat.zero_add, Nat.mul_add]
            cases hc' with
            | fixed hf => exact ⟨c + 1, .call (Module.callHead?_call os hf hg hen) hch, by omega⟩
            | picked hf hs =>
              have ht := hone.pick _ _ _ _ _ hs
              simp only [TraceEnd.trace] at ht
              exact ⟨0, .stop (Module.callHead?_picked os hf), by rw [ht]; omega⟩
        · have ht := hone.pick _ _ _ _ _ hs
          simp only [TraceEnd.trace] at ht
          exact .inr ⟨_, _, List.prefix_append _ _, mk (TraceEnd.notStuck_ok _ _ _)
            (.tailExhausted hreg hargs hT hos hpc hn hs), 0, .stop (Module.callHead?_picked os hpc), by
              rw [ht]; omega⟩
      | call hreg hargs hT hcal hcall =>
        cases hcall with
        | fault => cases hE
        | exhausted => cases hE
        | @invoke sym ts vals m' t₀ s' out hc hx =>
          obtain ⟨t₁, rfl, rfl⟩ := after_ret hE
          rcases (TraceM.run_except_bind _ _ _ _).1 hx with
            ⟨a, t₂, s₂, e', hd, hr, he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
          case inr.inl => cases he
          case inr.inr => cases he
          obtain ⟨t₃, rfl, rfl⟩ := after_ret he
          cases a with
          | fuelExhausted => cases (TraceM.run_except_pure _ _ _).1 hr
          | ret p =>
          obtain ⟨vs, i⟩ := p
          obtain ⟨hty, hlen, hp⟩ := resume_ret_inv (TraceEnd.notStuck_ok _ _ _) hr
          rcases hc.down (k := n) (j := j) with ⟨m, rfl, hc'⟩ | ⟨hn, hpc, hs⟩
          case inr =>
            have ht := hone.pick _ _ _ _ _ hs
            simp only [TraceEnd.trace] at ht
            exact .inr ⟨_, _, List.prefix_append _ _, mk (TraceEnd.notStuck_ok _ _ _)
              (.call hreg hargs hT hpc (.exhausted hpc hn hs)), 0, .stop (Module.callHead?_picked os hpc), by
                rw [ht]; omega⟩
          have hm := hone.calls hc'
          -- The call's own part, up to its return, cuts and spends its fuel on its steps.
          obtain ⟨c, hch, hcut, hslow, hleft⟩ : ∃ c, M.CallChain (o :: os) c ∧
              CutRet (dispatch respond M m sym ts vals.toDVals (returnTypes o.op)) j
                (fun t₄ => n + 1 ≤ W * Step.ticks (t₀ ++ t₄) + c) s' vs i t₂ s₂ ∧
              (∀ i', (dispatch respond M m sym ts vals.toDVals (returnTypes o.op)).run s'
                (.ok (.ok (.ret (vs, i')), t₂, s₂)) →
                i' ≤ m ∧ n + W ≤ i' + W * Step.ticks (t₀ ++ t₂) + c + 1) ∧ i ≤ m + j := by
            cases hg : M.func? sym with
            | some g =>
              rw [dispatch_func respond M hg] at hd ⊢
              have hup : i + Step.ticks t₂ ≤ m + j := enter_paced respond M hooks hone hU _ _ _ _ _ hd
              obtain ⟨body, genv, _, _, _, _, _, hen, hbody, -⟩ := enter_ret_inv hooks hd
              obtain ⟨cb, hcb, -⟩ := program_ret_le hooks hone hW hU _ _ _ _ _ _ _ _ _ hbody
              have hWb := hW _ _ hcb
              have low : ∀ i', (enter respond M m g vals.toDVals).run s' (.ok (.ok (.ret (vs, i')), t₂, s₂)) →
                  i' ≤ m ∧ m + W ≤ i' + W * Step.ticks t₂ + cb + 1 := fun i' hi' => by
                have hup' : i' + Step.ticks t₂ ≤ m := enter_paced respond M hooks hone hU _ _ _ _ _ hi'
                obtain ⟨body', genv', _, _, _, _, _, hen', hbody', ht'⟩ := enter_ret_inv hooks hi'
                rw [hen] at hen'
                cases hen'
                obtain ⟨c', hc', hle⟩ := program_ret_le hooks hone hW hU _ _ _ _ _ _ _ _ _ hbody'
                cases hc'.unique hcb
                exact ⟨by omega, by rw [ht']; exact hle⟩
              have cut : CutRet (enter respond M m g vals.toDVals) j
                  (fun t₄ => m ≤ W * Step.ticks t₄ + cb) s' vs i t₂ s₂ := by
                rcases entered m (by omega) _ _ _ _ _ _ _ _ hd with h' | ⟨t₄, s₄, hp₄, h', body', genv', c', hen', hc', hb⟩
                · exact .inl h'
                · rw [hen] at hen'
                  cases hen'
                  cases hc'.unique hcb
                  exact .inr ⟨t₄, s₄, hp₄, h', hb⟩
              have weaken : ∀ c, (∀ x, m ≤ W * x + cb → n + 1 ≤ W * (Step.ticks t₀ + x) + c) →
                  CutRet (enter respond M m g vals.toDVals) j
                    (fun t₄ => n + 1 ≤ W * Step.ticks (t₀ ++ t₄) + c) s' vs i t₂ s₂ := fun c hc =>
                cut.imp id fun ⟨t₄, s₄, hp₄, h', hb⟩ => ⟨t₄, s₄, hp₄, h', by
                  dsimp only
                  rw [Step.ticks_append]
                  exact hc _ hb⟩
              cases hc' with
              | fixed hf =>
                refine ⟨cb + 1, .call (Module.callHead?_call os hf hg hen) hcb, weaken _ fun x hx => ?_,
                  fun i' hi' => ?_, by omega⟩
                · simp only [Step.ticks, Nat.zero_add]
                  omega
                · have := low i' hi'
                  rw [List.nil_append]
                  omega
              | picked hf hs =>
                have ht := hone.pick _ _ _ _ _ hs
                simp only [TraceEnd.trace] at ht
                refine ⟨0, .stop (Module.callHead?_picked os hf), weaken _ fun x hx => ?_,
                  fun i' hi' => ?_, by omega⟩
                · rw [ht, Nat.mul_add]
                  omega
                · have := low i' hi'
                  rw [Step.ticks_append, Nat.mul_add, ht]
                  omega
            | none =>
              by_cases hdec : M.declares sym ts (returnTypes o.op) = true
              case neg =>
                simp only [dispatch, hg, hdec, Bool.false_eq_true, ite_false] at hd
                cases (TraceM.run_liftExcept _ _ _).1 hd
              rw [dispatch_decl respond M hU hg hdec] at hd ⊢
              have hi := exchange_left_le _ _ (m + j) _ _ _ _ _ _ hd
              have hos : M.callHead? (o :: os) = none := by
                cases hc' with
                | fixed hf => exact Module.callHead?_noFunc os hf hg
                | picked hf => exact Module.callHead?_picked os hf
              have hpick : n ≤ m + W * Step.ticks t₀ := by
                have : Step.ticks t₀ ≤ W * Step.ticks t₀ := Nat.le_mul_of_pos_left _ (by omega)
                omega
              have cut := exchange_cut_ret (W := W) hooks hone hU m (fun _ _ _ _ _ _ _ _ h => enter_ret_le hooks hone hW hU h)
                (fun m' hm' j g vs s ret k t s₁ h =>
                  (entered m' (by omega) j g vs s ret k t s₁ h).imp id
                    fun ⟨t₄, s₄, hp₄, h', _, _, c', _, hc', hb⟩ => ⟨t₄, s₄, hp₄, h', by
                      have := hW _ _ hc'
                      dsimp only
                      omega⟩) m (Nat.le_refl _) j _ _ _ _ _ _ hd
              refine ⟨0, .stop hos, ?_, fun i' hi' => ?_, hi⟩
              · rcases cut with h' | ⟨t₄, s₄, hp₄, h', hb⟩
                · exact .inl h'
                refine .inr ⟨t₄, s₄, hp₄, h', ?_⟩
                simp only [CallBoundary.ticks, Nat.mul_one] at hb
                dsimp only
                rw [Step.ticks_append, Nat.mul_add]
                omega
              · refine ⟨exchange_left_le _ _ m _ _ _ _ _ _ hi', ?_⟩
                have hle := exchange_ret_le (W := W) hooks hone hU m
                  (fun _ _ _ _ _ _ _ _ _ h => enter_ret_le hooks hone hW hU h) m (Nat.le_refl _) _ _ _ _ _ _ hi'
                simp only [CallBoundary.ticks, Nat.mul_one] at hle
                rw [Step.ticks_append, Nat.mul_add]
                omega
          rcases hcut with ⟨i', rfl, hd'⟩ | ⟨t₄, s₄, hp₄, hd', hb⟩
          · obtain ⟨hi', hlo⟩ := hslow i' hd'
            rw [Nat.min_eq_left hleft] at hp
            have install : ∀ {e : CompletedEnd d (Step A) (TraceState N w)}, e.NotStuck →
                (program respond M i' f ((o.results.map (·.1)).zip vs ++ env) os).run s₂ e →
                (program respond M (n + 1) f env (o :: os)).run s ((e.after t₂).after t₀) := fun {e} hne he => by
              refine mk hne.after.after (.call hreg hargs hT hcal (.invoke hc' ?_))
              refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hd', ?_, rfl⟩)
              rw [resume_ret respond M _ _ f env _ o os sym vs hty (Env.bind_ok _ _ hlen), Nat.min_eq_left hi']
              exact he
            rcases ih i' (by omega) _ _ _ _ _ _ _ _ _ hp with ⟨k', rfl, h'⟩ | ⟨t₅, s₅, hp₅, h', cr, hcr, hb⟩
            · exact .inl ⟨k', rfl, install (TraceEnd.notStuck_ok _ _ _) h'⟩
            · have := hW _ _ hcr
              refine .inr ⟨t₀ ++ (t₂ ++ t₅), s₅, (List.prefix_append_right_inj _).2
                ((List.prefix_append_right_inj _).2 hp₅), install (TraceEnd.notStuck_ok _ _ _) h', c, hch, ?_⟩
              rw [← List.append_assoc, Step.ticks_append, Nat.mul_add]
              omega
          · refine .inr ⟨t₀ ++ t₄, s₄, (List.prefix_append_right_inj _).2 (hp₄.trans (List.prefix_append _ _)),
              mk (TraceEnd.notStuck_ok _ _ _) (.call hreg hargs hT hcal
                (.invoke (out := .ok (.ok .fuelExhausted, t₄, s₄)) hc' ?_)), c, hch, hb⟩
            exact resume_exh respond M hd'

/-- A return of an entered function, cut to a smaller budget, returns with as
many fewer steps left, or runs out of fuel after a prefix of its marked trace,
having spent at most `W` steps of fuel on each step it shows and fewer than
`W` before the first. -/
theorem enter_cut_ret (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond)
    (hW : ∀ os c, M.CallChain os c → c + 2 ≤ W) (hU : M.Unmarked) {n j : Nat}
    {g : Func d} {vs ret : List (DVal d)} {k : Nat} {t : List (Step A)} {s s₁ : TraceState N w}
    (h : (enter respond M (n + j) g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁))) :
    CutRet (enter respond M n g vs) j (fun t₀ => n < W * Step.ticks t₀ + W) s ret k t s₁ := by
  obtain ⟨body, genv, hen⟩ := enter_ok respond (TraceEnd.notStuck_ok _ _ _) h
  exact (enter_cut_of hooks hen (fun _ _ _ _ _ _ hp => program_cut_ret hooks hone hW hU n _ _ _ _ _ _ _ _ _ hp)
    h).imp id fun ⟨t₀, s₀, hp, h', t₁, ht, c, hc, hb⟩ => ⟨t₀, s₀, hp, h', by
      have := hW _ _ hc
      dsimp only
      rw [← ht]
      omega⟩

end Koan.CallInteraction
