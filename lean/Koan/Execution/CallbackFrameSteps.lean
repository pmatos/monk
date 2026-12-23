import Koan.Execution.CallbackCut
import Koan.Execution.CallbackHalf

/-!
# The moves into and out of a marked call's frame are steps

A call of a declaration that the module gives a marked signature runs in the
declaration's own frame (`Func.extCallAwait`). The moves follow such a call
into its frame, where it waits for the world (`CCfg.Move.frame`), through the
callbacks that the world makes from inside the frame
(`CCfg.Move.frameCallback`, `CCfg.Move.frameBack`), and out of the frame when
the world finishes the call (`CCfg.Move.frameFinish`). Each is a `TStep` over
half steps, as the moves of `Koan.Execution.CallbackSteps` are, when the
places of a call show nothing and every op and response shows exactly its
step.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

variable {respond M}

/-- A marked call that runs out of fuel inside its frame makes its caller do
so, after the call's picking, slots and arguments. -/
theorem CCfg.frame_exh {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {s s₁ : TraceState N w} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
    {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} {e : Extern d}
    {slots : List (Option (DVal d))} {t₁ : List (Step A)} {s₂ : TraceState N w}
    {args' : List (DVal d)} {t₂ : List (Step A)} {s₃ : TraceState N w}
    (hreg : o.ownsCoreRegion = false) (hargs : env.operands (sig o.op) o.operands = .ok args)
    (hT : isTerminator o.op = false) (hc : Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁)
    (hg : M.func? sym = none) (hd : M.declares sym ts (returnTypes o.op) = true)
    (he : M.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e) (hm : e.marked = true)
    (hs : resultSlots (m := TraceM (Step A) (TraceState N w))
      (padAttrs (returnTypes o.op).length e.resultAttrs) (returnTypes o.op) s₁ (.ok (slots, t₁, s₂)))
    (ha : enterArgs (m := TraceM (Step A) (TraceState N w)) (Func.paramAttrsAll e.func) cargs.toDVals
      { s₂ with mem := s₂.mem.enter } (.ok (args', t₂, s₃)))
    {m : Nat} {mt₁ : List (Step A)}
    (h₁ : (CCfg.framed f env o os sym ts (padAttrs (returnTypes o.op).length e.resultAttrs) slots
      (.invoke (hiddenSlots slots ++ args')) s₃).exh respond M m mt₁) :
    (CCfg.run f env (o :: os) s).exh respond M (m + (δ - 0) + 1) (t₀ ++ (t₁ ++ t₂) ++ mt₁) := by
  obtain ⟨s₄, h₁⟩ := h₁
  refine ⟨s₄, ?_⟩
  rw [List.append_assoc]
  exact selectedPath respond (out := .ok (.ok .fuelExhausted, (t₁ ++ t₂) ++ mt₁, s₄)) hreg hargs hT (hc.at m)
    (dispatch_framed_bind respond M hg hd he hm hs ha (E := .ok (.ok .fuelExhausted, mt₁, s₄)) h₁)

/-- A move into a marked declaration's frame is a step over half steps. -/
theorem CCfg.Move.tStep_frame (hsil : HooksSilent (Step A) (TraceState N w) d)
    (hone : OneStep respond) {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {s s₁ : TraceState N w} {args : HVector toType (sig o.op)} {δ : Nat} {sym : Name}
    {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)} {e : Extern d}
    {slots : List (Option (DVal d))} {t₁ : List (Step A)} {s₂ : TraceState N w}
    {args' : List (DVal d)} {t₂ : List (Step A)} {s₃ : TraceState N w}
    (hreg : o.ownsCoreRegion = false) (hargs : env.operands (sig o.op) o.operands = .ok args)
    (hT : isTerminator o.op = false) (hc : Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁)
    (hg : M.func? sym = none) (hd : M.declares sym ts (returnTypes o.op) = true)
    (he : M.externAt? sym ts (returnTypes o.op) (siteAttrs o.op) = some e) (hm : e.marked = true)
    (hs : resultSlots (m := TraceM (Step A) (TraceState N w))
      (padAttrs (returnTypes o.op).length e.resultAttrs) (returnTypes o.op) s₁ (.ok (slots, t₁, s₂)))
    (ha : enterArgs (m := TraceM (Step A) (TraceState N w)) (Func.paramAttrsAll e.func) cargs.toDVals
      { s₂ with mem := s₂.mem.enter } (.ok (args', t₂, s₃))) :
    let c₁ : CCfg d N w := .framed f env o os sym ts (padAttrs (returnTypes o.op).length e.resultAttrs) slots
      (.invoke (hiddenSlots slots ++ args')) s₃
    TStep ((CCfg.run f env (o :: os) s).half respond M) (c₁.half respond M) (t₀ ++ (t₁ ++ t₂))
      ((CCfg.run f env (o :: os) s).halfFuel c₁ (δ + 1)) := by
  intro c₁
  have hp := HooksSilent.places hsil
  have h₁ : t₁ = [] := hp.1 _ _ _ _ hs
  have h₂ : t₂ = [] := hp.2.1 _ _ _ _ ha
  have ht := (hone.calls hc).2
  refine CCfg.tStep_half respond M (by simp only [c₁, CCfg.halfFuel, CCfg.pend, h₁, h₂, List.append_nil]; omega)
    (by simp only [c₁, CCfg.pend]; omega) fun n => ?_
  rcases Nat.lt_trichotomy n δ with hn | rfl | hn
  · have := hc.le
    obtain rfl : n = 0 := by omega
    exact .inl ⟨by simp only [c₁, CCfg.pend]; omega, [], CCfg.exh_zero respond M _ _ _ _, List.nil_prefix⟩
  · refine .inr (.inl ⟨rfl, rfl, rfl, ?_⟩)
    simpa only [h₁, h₂, List.append_nil] using CCfg.pick_exh (respond := respond) hreg hargs hT hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + (δ - 0) + 1 := ⟨n - δ - 1, by omega⟩
    exact .inr (.inr ⟨m, by simp only [c₁, CCfg.pend]; omega, by omega, fun mt₁ h =>
      CCfg.frame_exh hreg hargs hT hc hg hd he hm hs ha h⟩)

/-- A response that finishes a marked call is a step over half steps out of
its frame. -/
theorem CCfg.Move.tStep_frameFinish (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond)
    {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)} {name : Name}
    {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))} {phase : CallBoundary d}
    {s s₁ s₂ : TraceState N w} {vs ws : List (DVal d)} {t t' : List (Step A)}
    (hresp : respond M name ts (requestedResults (returnTypes o.op) slots) phase s (.ok (.finish vs, t, s₁)))
    (hty : vs.map (·.1) = requestedResults (returnTypes o.op) slots)
    (hl : leaveResults (m := TraceM (Step A) (TraceState N w)) as slots (fillSlots slots vs) s₁ (.ok (ws, t', s₂)))
    (hty' : ws.map (·.1) = returnTypes o.op) (hlen : (o.results.map (·.1)).length = ws.length) :
    let c₁ : CCfg d N w := .run f ((o.results.map (·.1)).zip ws ++ env) os { s₂ with mem := s₂.mem.exit }
    TStep ((CCfg.framed f env o os name ts as slots phase s).half respond M) (c₁.half respond M) (t ++ t')
      ((CCfg.framed f env o os name ts as slots phase s).halfFuel c₁ 0) := by
  intro c₁
  have ht := hone.response hresp
  have ht' : Step.ticks t' = 0 := (HooksNoStep.places hooks).2.2 _ _ _ _ _ hl
  have hph : phase.ticks ≤ 1 := by cases phase <;> simp [CallBoundary.ticks]
  refine CCfg.tStep_half respond M (by simp only [c₁, CCfg.halfFuel, CCfg.pend, Step.ticks_append]; omega)
    (by simp [c₁, CCfg.pend]) fun n => .inr (.inr ⟨n, by simp [c₁, CCfg.pend], by omega,
      fun mt₁ ⟨s₃, h₁⟩ => ⟨s₃, ?_⟩⟩)
  simp only [c₁, CCfg.body, CCfg.state] at h₁ ⊢
  refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (ws, n), t ++ t', { s₂ with mem := s₂.mem.exit },
    .ok (.ok .fuelExhausted, mt₁, s₃), framedCall_finish respond M hresp hty hl, ?_, rfl⟩)
  rw [resume_ret respond M _ _ f env _ o os name ws hty' (Env.bind_ok _ _ hlen), Nat.min_self]
  exact h₁

/-- A callback from inside a marked declaration's frame is a step over half
steps. -/
theorem CCfg.Move.tStep_frameCallback (hooks : HooksNoStep A (TraceState N w) d)
    (hone : OneStep respond) {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {name : Name} {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))}
    {phase : CallBoundary d} {s s₁ : TraceState N w} {g : Func d} {vs : List (DVal d)} {t : List (Step A)}
    {body : List (Operation d)} {genv : Env d} {t₁ : List (Step A)} {s₂ : TraceState N w} {env₁ : Env d}
    (hresp : respond M name ts (requestedResults (returnTypes o.op) slots) phase s (.ok (.invoke g vs, t, s₁)))
    (hen : g.enter vs = .ok (body, genv)) (hE : Func.TEnters (Step A) g vs s₁ t₁ s₂ env₁) :
    TStep ((CCfg.framed f env o os name ts as slots phase s).half respond M)
      ((CCfg.run g env₁ body s₂).half respond M) (t ++ t₁)
      ((CCfg.framed f env o os name ts as slots phase s).halfFuel (.run g env₁ body s₂) 0) := by
  have ht := hone.response hresp
  have ht₁ := hE.ticks hooks
  have hph : phase.ticks ≤ 1 := by cases phase <;> simp [CallBoundary.ticks]
  refine CCfg.tStep_half respond M (by simp only [CCfg.halfFuel, CCfg.pend, Step.ticks_append]; omega)
    (by simp [CCfg.pend]) fun n => .inr (.inr ⟨n, by simp [CCfg.pend], by omega, fun mt₁ h₁ => ?_⟩)
  obtain ⟨s₃, h₂⟩ := enter_exh respond M hen hE h₁
  rw [List.append_assoc]
  refine ⟨{ s₃ with mem := s₃.mem.exit },
    CCfg.framed_of_exchange respond M (E := .ok (.ok .fuelExhausted, t ++ (t₁ ++ mt₁), s₃)) ?_
      (fun _ _ _ h => nomatch h)⟩
  rw [exchange.eq_def]
  refine (TraceM.run_lift_bind _ _ _ _).2
    (.inl ⟨.invoke g vs, t, s₁, .ok (.ok .fuelExhausted, t₁ ++ mt₁, s₃), hresp, ?_, rfl⟩)
  exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, t₁ ++ mt₁, s₃,
    .ok (.ok .fuelExhausted, [], s₃), h₂, (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)

/-- A callback from inside a marked declaration's frame that returns is a
step over half steps. -/
theorem CCfg.Move.tStep_frameBack (hooks : HooksNoStep A (TraceState N w) d)
    (hone : OneStep respond) {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {name : Name} {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))}
    {phase : CallBoundary d} {s s₁ s₂ : TraceState N w} {g : Func d} {vs ret : List (DVal d)}
    {t t' : List (Step A)} {U k : Nat}
    (hresp : respond M name ts (requestedResults (returnTypes o.op) slots) phase s (.ok (.invoke g vs, t, s₁)))
    (hx : (CallInteraction.enter respond M U g vs).run s₁ (.ok (.ok (.ret (ret, k)), t', s₂))) :
    TStep ((CCfg.framed f env o os name ts as slots phase s).half respond M)
      ((CCfg.framed f env o os name ts as slots (.returned ret) s₂).half respond M) (t ++ t')
      ((CCfg.framed f env o os name ts as slots phase s).halfFuel
        (.framed f env o os name ts as slots (.returned ret) s₂) (U + 1)) := by
  have ht := hone.response hresp
  have hph : phase.ticks ≤ 1 := by cases phase <;> simp [CallBoundary.ticks]
  have ht' : k + Step.ticks t' ≤ U := enter_paced respond M hooks hone U _ _ _ _ hx
  -- A callback that runs out of fuel, or returns with none left to go on.
  have short : ∀ {n : Nat} {t₁ : List (Step A)} {s' : TraceState N w},
      (CallInteraction.enter respond M n g vs).run s₁ (.ok (.ok .fuelExhausted, t₁, s')) →
      (CCfg.framed f env o os name ts as slots phase s).exh respond M n (t ++ t₁) := fun {n t₁ s'} h => by
    refine ⟨{ s' with mem := s'.mem.exit },
      CCfg.framed_of_exchange respond M (E := .ok (.ok .fuelExhausted, t ++ t₁, s')) ?_
        (fun _ _ _ h => nomatch h)⟩
    rw [exchange.eq_def]
    refine (TraceM.run_lift_bind _ _ _ _).2
      (.inl ⟨.invoke g vs, t, s₁, .ok (.ok .fuelExhausted, t₁, s'), hresp, ?_, rfl⟩)
    exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.fuelExhausted, t₁, s', .ok (.ok .fuelExhausted, [], s'),
      h, (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)
  have rest : ∀ m k', (CallInteraction.enter respond M (m + 1) g vs).run s₁
        (.ok (.ok (.ret (ret, k')), t', s₂)) → ∀ mt₁,
      (CCfg.framed f env o os name ts as slots (.returned ret) s₂).exh respond M (min k' m) mt₁ →
      (CCfg.framed f env o os name ts as slots phase s).exh respond M (m + 1) (t ++ t' ++ mt₁) :=
    fun m k' hk' mt₁ ⟨s₃, h₁⟩ => by
      refine ⟨s₃, ?_⟩
      simp only [CCfg.body, CCfg.state] at h₁ ⊢
      exact run_after_bind (framedCall_back respond M hresp hk') _ (.ok (.ok .fuelExhausted, mt₁, s₃))
        ((framed_resume respond M (min k' m) (m + 1) (by omega) f env o os name ts as slots _).2 h₁)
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
