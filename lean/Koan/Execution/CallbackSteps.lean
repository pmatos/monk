import Koan.Execution.CallbackFrameSteps

/-!
# The moves of a callback run are steps

Every move of a callback run is a `TStep` over half steps
(`CCfg.Move.tStep`), when every op and response shows exactly its step
(`OneStep`). A move whose fuel is fixed goes on at every budget that covers
it, and below that shows part of its trace. A callee or a callback that
returned at the budget `U` returns at a larger one too, with as many more
steps left (`enter_up`). Cut to a smaller one (`enter_cut`), it returns with
as many fewer, or runs out of fuel within the move's trace. Its steps take at
most its fuel (`enter_paced`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d}

/-- Every move of a callback run is a step over half steps. -/
theorem CCfg.Move.tStep (hsil : HooksSilent (Step A) (TraceState N w) d)
    (hone : OneStep respond) {c c₁ : CCfg d N w} {t : List (Step A)} {F : Nat}
    (h : CCfg.Move respond M c c₁ t F) :
    TStep (c.half respond M) (c₁.half respond M) t (c.halfFuel c₁ F) := by
  have hooks := HooksSilent.noStep hsil
  cases h with
  | denote hreg hargs hT hc hx hlen =>
    have ht := hone.denote _ _ _ _ hx
    simp only [TraceEnd.trace] at ht
    refine CCfg.tStep_half respond M (by simp only [CCfg.halfFuel, CCfg.pend]; omega)
      (by simp [CCfg.pend]) fun n => ?_
    cases n with
    | zero => exact .inl ⟨by simp [CCfg.pend], [], CCfg.exh_zero respond M _ _ _ _, List.nil_prefix⟩
    | succ n =>
      exact .inr (.inr ⟨n, by simp only [CCfg.pend]; omega, by omega, fun mt₁ ⟨s₂, h₁⟩ =>
        ⟨s₂, (head_iff respond (TraceEnd.notStuck_ok _ _ _)).2 (.denote hreg hargs hT hc hx hlen h₁)⟩⟩)
  | goto hreg hargs hT hos hx hj hc =>
    have ht := hone.exit _ _ _ _ hx
    simp only [TraceEnd.trace] at ht
    refine CCfg.tStep_half respond M (by simp only [CCfg.halfFuel, CCfg.pend]; omega)
      (by simp [CCfg.pend]) fun n => ?_
    cases n with
    | zero => exact .inl ⟨by simp [CCfg.pend], [], CCfg.exh_zero respond M _ _ _ _, List.nil_prefix⟩
    | succ n =>
      exact .inr (.inr ⟨n, by simp only [CCfg.pend]; omega, by omega, fun mt₁ ⟨s₂, h₁⟩ =>
        ⟨s₂, (head_iff respond (TraceEnd.notStuck_ok _ _ _)).2 (.goto hreg hargs hT hos hc hx hj h₁)⟩⟩)
  | @enter f env o os s s₁ args δ sym ts cargs t₀ g body genv t₁ s₂ env₁ hreg hargs hT hc hg hen hE =>
    have ht := (hone.calls hc).2
    have ht₁ := hE.ticks hooks
    refine CCfg.tStep_half respond M (by simp only [CCfg.halfFuel, CCfg.pend, Step.ticks_append]; omega)
      (by simp only [CCfg.pend]; omega) fun n => ?_
    rcases Nat.lt_trichotomy n δ with hn | rfl | hn
    · have := hc.le
      obtain rfl : n = 0 := by omega
      exact .inl ⟨by simp only [CCfg.pend]; omega, [], CCfg.exh_zero respond M _ _ _ _, List.nil_prefix⟩
    · exact .inl ⟨by simp only [CCfg.pend]; omega, t₀, CCfg.pick_exh hreg hargs hT hc, List.prefix_append _ _⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + (δ - 0) + 1 := ⟨n - δ - 1, by omega⟩
      refine .inr (.inr ⟨m, by simp only [CCfg.pend]; omega, by omega, fun mt₁ h₁ => ?_⟩)
      obtain ⟨s₃, h₂⟩ := enter_exh respond M hen hE h₁
      rw [List.append_assoc]
      refine ⟨s₃, selectedPath respond (out := .ok (.ok .fuelExhausted, t₁ ++ mt₁, s₃)) hreg hargs hT (hc.at m)
        ?_⟩
      rw [dispatch_func respond M hg]
      exact resume_exh respond M h₂
  | @tail f env o os s s₁ args δ sym ts cargs t₀ g body genv t₁ s₂ env₁ hreg hargs hT hos hc hg hgr hen
      hE =>
    have ht := (hone.tails hc).2
    have ht₁ := hE.ticks hooks
    refine CCfg.tStep_half respond M (by simp only [CCfg.halfFuel, CCfg.pend, Step.ticks_append]; omega)
      (by simp only [CCfg.pend]; omega) fun n => ?_
    rcases Nat.lt_trichotomy n δ with hn | rfl | hn
    · have := hc.le
      obtain rfl : n = 0 := by omega
      exact .inl ⟨by simp only [CCfg.pend]; omega, [], CCfg.exh_zero respond M _ _ _ _, List.nil_prefix⟩
    · refine .inl ⟨by simp only [CCfg.pend]; omega, t₀, ?_, List.prefix_append _ _⟩
      cases hc with
      | fixed _ => exact CCfg.exh_zero respond M _ _ _ _
      | picked hp hs =>
        exact ⟨_, (head_iff respond (TraceEnd.notStuck_ok _ _ _)).2
          (.tailExhausted hreg hargs hT hos hp rfl hs)⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + (δ - 0) + 1 := ⟨n - δ - 1, by omega⟩
      refine .inr (.inr ⟨m, by simp only [CCfg.pend]; omega, by omega, fun mt₁ ⟨s₃, h₁⟩ => ?_⟩)
      rw [List.append_assoc]
      exact ⟨_, (head_iff respond (TraceEnd.notStuck_ok _ _ _)).2 (.tail hreg hargs hT hos (hc.at m) hg hgr hen
        (Func.tailBody_exh_iff.2 ⟨_, _, _, _, hE, h₁, rfl⟩))⟩
  | @ret f env o os s s₁ s₂ args δ sym ts cargs t₀ g U k vs t hreg hargs hT hc hg hx hty hlen =>
    have ht₀ := (hone.calls hc).2
    have ht : k + Step.ticks t ≤ U := enter_paced respond M hooks hone U _ _ _ _ hx
    refine CCfg.tStep_half respond M
      (by simp only [CCfg.halfFuel, CCfg.pend, Step.ticks_append]; omega)
      (by simp only [CCfg.pend]; omega) fun n => ?_
    rcases Nat.lt_trichotomy n δ with hn | rfl | hn
    · have := hc.le
      obtain rfl : n = 0 := by omega
      exact .inl ⟨by simp only [CCfg.pend]; omega, [], CCfg.exh_zero respond M _ _ _ _, List.nil_prefix⟩
    · exact .inl ⟨by simp only [CCfg.pend]; omega, t₀, CCfg.pick_exh hreg hargs hT hc,
        List.prefix_append _ _⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + (δ - 0) + 1 := ⟨n - δ - 1, by omega⟩
    have rest : ∀ k', (CallInteraction.enter respond M m g cargs.toDVals).run s₁ (.ok (.ok (.ret (vs, k')), t, s₂)) →
        ∀ mt₁, (CCfg.run f ((o.results.map (·.1)).zip vs ++ env) os s₂).exh respond M (min k' m) mt₁ →
        (CCfg.run f env (o :: os) s).exh respond M (m + (δ - 0) + 1) (t₀ ++ t ++ mt₁) :=
      fun k' hk' mt₁ ⟨s₃, h₁⟩ => by
        refine ⟨s₃, ?_⟩
        rw [List.append_assoc]
        refine selectedPath respond (out := .ok (.ok .fuelExhausted, t ++ mt₁, s₃)) hreg hargs hT (hc.at m) ?_
        rw [dispatch_func respond M hg]
        refine (TraceM.run_except_bind _ _ _ _).2
          (.inl ⟨.ret (vs, k'), t, s₂, .ok (.ok .fuelExhausted, mt₁, s₃), hk', ?_, rfl⟩)
        rw [resume_ret respond M _ _ f env _ o os sym vs hty (Env.bind_ok _ _ hlen)]
        exact h₁
    rcases Nat.lt_or_ge m U with hm | hm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
      obtain ⟨e, he, hcut⟩ := enter_cut (j + 1) m respond M g cargs.toDVals _ _ hx (TraceEnd.notStuck_ok _ _ _)
      rcases hcut with ⟨v, k', t', s', heq, rfl⟩ | ⟨_, _, heq, _⟩ | ⟨t₁, s', hp, rfl⟩
      · simp only [Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := heq
        exact .inr (.inr ⟨min k' m, by simp only [CCfg.pend]; omega, by omega, rest k' he⟩)
      · cases heq
      · refine .inl ⟨by simp only [CCfg.pend]; omega, t₀ ++ t₁, ⟨s', ?_⟩,
          (List.prefix_append_right_inj t₀).2 hp⟩
        refine selectedPath respond (out := .ok (.ok .fuelExhausted, t₁, s')) hreg hargs hT (hc.at m) ?_
        rw [dispatch_func respond M hg]
        exact resume_exh respond M he
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hup := enter_up respond M b U g cargs.toDVals _ _ hx trivial
      exact .inr (.inr ⟨min (k + b) (U + b), by simp only [CCfg.pend]; omega, by omega, rest _ hup⟩)
  | frame hreg hargs hT hc hg hd he hm hs ha =>
    exact CCfg.Move.tStep_frame hsil hone hreg hargs hT hc hg hd he hm hs ha
  | frameFinish hresp hty hl hty' hlen => exact CCfg.Move.tStep_frameFinish hooks hone hresp hty hl hty' hlen
  | frameCallback hresp hen hE => exact CCfg.Move.tStep_frameCallback hooks hone hresp hen hE
  | frameBack hresp hx => exact CCfg.Move.tStep_frameBack hooks hone hresp hx
  | @request f env o os s s₁ args δ sym ts cargs t₀ hreg hargs hT hc hg hd hm =>
    have ht := (hone.calls hc).2
    refine CCfg.tStep_half respond M (by simp only [CCfg.halfFuel, CCfg.pend]; omega)
      (by simp only [CCfg.pend]; omega) fun n => ?_
    rcases Nat.lt_trichotomy n δ with hn | rfl | hn
    · have := hc.le
      obtain rfl : n = 0 := by omega
      exact .inl ⟨by simp only [CCfg.pend]; omega, [], CCfg.exh_zero respond M _ _ _ _, List.nil_prefix⟩
    · exact .inr (.inl ⟨rfl, rfl, rfl, CCfg.pick_exh hreg hargs hT hc⟩)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + (δ - 0) + 1 := ⟨n - δ - 1, by omega⟩
      refine .inr (.inr ⟨m, by simp only [CCfg.pend]; omega, by omega, fun mt₁ ⟨s₂, h₁⟩ => ⟨s₂, ?_⟩⟩)
      refine selectedPath respond (out := .ok (.ok .fuelExhausted, mt₁, s₂)) hreg hargs hT (hc.at m) ?_
      rw [dispatch_decl respond M hg hd hm]
      exact h₁
  | @finish f env o os name ts phase s s₁ vs t hresp hty hlen =>
    have ht := hone.response hresp
    have hph : phase.ticks ≤ 1 := by cases phase <;> simp [CallBoundary.ticks]
    refine CCfg.tStep_half respond M (by simp only [CCfg.halfFuel, CCfg.pend]; omega)
      (by simp [CCfg.pend]) fun n => .inr (.inr ⟨n, by simp [CCfg.pend], by omega, fun mt₁ ⟨s₂, h₁⟩ => ⟨s₂, ?_⟩⟩)
    simp only [CCfg.body, CCfg.state] at h₁ ⊢
    refine (TraceM.run_except_bind _ _ _ _).2
      (.inl ⟨.ret (vs, n), t, s₁, .ok (.ok .fuelExhausted, mt₁, s₂), ?_, ?_, rfl⟩)
    · rw [exchange.eq_def]
      refine (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨.finish vs, t, s₁, .ok (.ok (.ret (vs, n)), [], s₁),
        hresp, (TraceM.run_except_pure _ _ _).2 rfl, ?_⟩)
      simp [TraceEnd.after]
    · rw [resume_ret respond M _ _ f env _ o os name vs hty (Env.bind_ok _ _ hlen), Nat.min_self]
      exact h₁
  | @callback f env o os name ts phase s s₁ g vs t body genv t₁ s₂ env₁ hresp hen hE =>
    have ht := hone.response hresp
    have ht₁ := hE.ticks hooks
    have hph : phase.ticks ≤ 1 := by cases phase <;> simp [CallBoundary.ticks]
    refine CCfg.tStep_half respond M (by simp only [CCfg.halfFuel, CCfg.pend, Step.ticks_append]; omega)
      (by simp [CCfg.pend]) fun n => .inr (.inr ⟨n, by simp [CCfg.pend], by omega, fun mt₁ h₁ => ?_⟩)
    obtain ⟨s₃, h₂⟩ := enter_exh respond M hen hE h₁
    rw [List.append_assoc]
    refine ⟨s₃, resume_exh respond M ?_⟩
    rw [exchange.eq_def]
    refine (TraceM.run_lift_bind _ _ _ _).2
      (.inl ⟨.invoke g vs, t, s₁, .ok (.ok .fuelExhausted, t₁ ++ mt₁, s₃), hresp, ?_, rfl⟩)
    exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, t₁ ++ mt₁, s₃,
      .ok (.ok .fuelExhausted, [], s₃), h₂, (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)
  | @back f env o os name ts phase s s₁ s₂ g vs ret t t' U k hresp hx =>
    have ht := hone.response hresp
    have hph : phase.ticks ≤ 1 := by cases phase <;> simp [CallBoundary.ticks]
    have ht' : k + Step.ticks t' ≤ U := enter_paced respond M hooks hone U _ _ _ _ hx
    -- A callback that runs out of fuel, or returns with none left to go on.
    have short : ∀ {n : Nat} {t₁ : List (Step A)} {s' : TraceState N w},
        (CallInteraction.enter respond M n g vs).run s₁ (.ok (.ok .fuelExhausted, t₁, s')) →
        (CCfg.wait f env o os name ts phase s).exh respond M n (t ++ t₁) := fun {n t₁ s'} h => by
      refine ⟨s', resume_exh respond M ?_⟩
      rw [exchange.eq_def]
      refine (TraceM.run_lift_bind _ _ _ _).2
        (.inl ⟨.invoke g vs, t, s₁, .ok (.ok .fuelExhausted, t₁, s'), hresp, ?_, rfl⟩)
      exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, t₁, s', .ok (.ok .fuelExhausted, [], s'),
        h, (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)
    have rest : ∀ m k', (CallInteraction.enter respond M (m + 1) g vs).run s₁
          (.ok (.ok (.ret (ret, k')), t', s₂)) → ∀ mt₁,
        (CCfg.wait f env o os name ts (.returned ret) s₂).exh respond M (min k' m) mt₁ →
        (CCfg.wait f env o os name ts phase s).exh respond M (m + 1) (t ++ t' ++ mt₁) :=
      fun m k' hk' mt₁ ⟨s₃, h₁⟩ => by
        refine ⟨s₃, ?_⟩
        simp only [CCfg.body, CCfg.state] at h₁ ⊢
        have h₁ := (wait_exh_resume respond M (min k' m) (m + 1) (by omega) f env o os name ts _).2 h₁
        rw [exchange.eq_def, bind_assoc, List.append_assoc]
        refine (TraceM.run_lift_bind _ _ _ _).2
          (.inl ⟨.invoke g vs, t, s₁, .ok (.ok .fuelExhausted, t' ++ mt₁, s₃), hresp, ?_, rfl⟩)
        simp only [bind_assoc]
        refine (TraceM.run_except_bind _ _ _ _).2
          (.inl ⟨.ret (ret, k'), t', s₂, .ok (.ok .fuelExhausted, mt₁, s₃), hk', ?_, rfl⟩)
        show ExceptT.run (exchange (respond M name ts (returnTypes o.op)) (m + 1)
          (fun k _ => CallInteraction.enter respond M k) (min k' m) _ (.returned ret) >>=
            resume respond M (m + 1) f env o os name) s₂ _
        rw [exchange_bound]
        exact h₁
    refine CCfg.tStep_half respond M
      (by simp only [CCfg.halfFuel, CCfg.pend, Step.ticks_append]; omega)
      (by simp only [CCfg.pend]; omega) fun n => ?_
    rcases Nat.lt_or_ge n U with hn | hn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hn
      obtain ⟨e, he, hcut⟩ := enter_cut (j + 1) n respond M g vs _ _ hx (TraceEnd.notStuck_ok _ _ _)
      rcases hcut with ⟨v, k', t₁, s', heq, rfl⟩ | ⟨_, _, heq, _⟩ | ⟨t₁, s', hp, rfl⟩
      · simp only [Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := heq
        cases n with
        | zero => exact absurd he (enter_zero respond M)
        | succ m =>
          exact .inr (.inr ⟨min k' m, by simp only [CCfg.pend]; omega, by omega, rest m k' he⟩)
      · cases heq
      · exact .inl ⟨by simp only [CCfg.pend]; omega, t ++ t₁, short he, (List.prefix_append_right_inj t).2 hp⟩
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hup := enter_up respond M b U g vs _ _ hx trivial
      cases hm : U + b with
      | zero => rw [hm] at hup; exact absurd hup (enter_zero respond M)
      | succ m =>
        rw [hm] at hup
        exact .inr (.inr ⟨min (k + b) m, by simp only [CCfg.pend]; omega, by omega, rest m _ hup⟩)

end Koan.CallInteraction
