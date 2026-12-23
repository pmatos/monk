import Koan.Execution.ExternalCallPaths
import Koan.Execution.CallbackFrameRuns
import Koan.Execution.CallbackEntry

/-!
# Moves of a run with callbacks go on and hit UB

More fuel lets a configuration's program return with as many more steps
left, and leaves its UB as it is (`CCfg.up`). An exchange returns with at
most the steps of fuel it was given (`exchange_left_le`), so the caller it
resumes runs the same at any larger budget (`resume_le`, `wait_ub_resume`).
UB of the configuration that a move goes on to is UB of the configuration,
after the move's marked trace (`CCfg.Move.ub`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  (respond : Respond d (TraceM (Step A) (TraceState N w))) (M : Module d)

/-- A call of a function of the module dispatches to its entry. -/
theorem dispatch_func {n : Nat} {sym : Name} {ts : List d.Ty} {vs : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    {g : Func d} (hg : M.func? sym = some g) :
    dispatch respond M n sym ts vs rs site = enter respond M n g vs := by
  simp only [dispatch, hg]

/-- A call of a declaration that the module gives no marked signature
dispatches to an exchange with the world. -/
theorem dispatch_decl {n : Nat} {sym : Name} {ts : List d.Ty} {vs : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)}
    (hg : M.func? sym = none) (hd : M.declares sym ts rs = true)
    (hm : ∀ e, M.externAt? sym ts rs site = some e → e.marked = false) :
    dispatch respond M n sym ts vs rs site =
      exchange (respond M sym ts rs) n (fun k _ => enter respond M k) n (Nat.le_refl _) (.invoke vs) := by
  simp only [dispatch, hg, hd, ite_true]
  unfold CallInteraction.interactCall
  cases hx : M.externAt? sym ts rs site with
  | none => rfl
  | some e =>
    dsimp only
    rw [Func.extCallAwait_unmarked (m := TraceM (Step A) (TraceState N w)) (hm e hx), Module.externAt?_name hx]

/-- More fuel lets a resumed caller return with as many more steps left. -/
theorem resume_up (j n : Nat) (f : Func d) (env : Env d) (o : Operation d) (os : List (Operation d))
    (name : Name) (vs : List (DVal d)) (k : Nat) :
    Up j (resume respond M n f env o os name (.ret (vs, k)))
      (resume respond M (n + j) f env o os name (.ret (vs, k + j))) := by
  by_cases hty : vs.map (·.1) = returnTypes o.op
  · simp only [resume, hty, ite_true, Nat.add_min_add_right]
    apply Up.bind
    intro env'
    exact runOps_up j respond M _ f env' os
  · simp only [resume, hty, ite_false]
    split <;> exact Up.stuck _ _ _

/-- More fuel lets an entered function return with as many more steps left. -/
theorem enter_up (j k : Nat) (g : Func d) (vs : List (DVal d)) :
    Up j (enter respond M k g vs) (enter respond M (k + j) g vs) :=
  Up.callWith fun g env os => runOps_up j respond M k g env os

/-- More fuel lets a configuration's program return with as many more steps
left, after the same acts, and leaves its UB as it is. -/
theorem CCfg.up (j : Nat) (c : CCfg d N w) (n : Nat) :
    Up j (c.body respond M n) (c.body respond M (n + j)) := by
  cases c with
  | run f env os s => exact runOps_up j respond M n f env os
  | wait f env o os name ts phase s =>
    exact Up.bindResult (exchange_up j _ (enter respond M) n (fun k _ g vs => enter_up respond M j k g vs)
      n (Nat.le_refl _) phase)
      (fun vs k => resume_up respond M j n f env o os name vs k) rfl
  | framed f env o os name ts as slots phase s =>
    exact Up.bindResult (framedCall_up respond M j n name ts as slots _ phase)
      (fun vs k => resume_up respond M j n f env o os name vs k) rfl

/-- A waiting declaration hits the same UB whatever fuel its caller resumes
with, at least the exchange's. -/
theorem wait_ub_resume (b m : Nat) (hb : b ≤ m) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (name : Name) (ts : List d.Ty) (phase : CallBoundary d)
    {s : TraceState N w} {r : String} {mt : List (Step A)}
    (h : (exchange (respond M name ts (returnTypes o.op)) b (fun k _ => enter respond M k) b
      (Nat.le_refl _) phase >>= resume respond M b f env o os name).run s (.error (r, mt))) :
    (exchange (respond M name ts (returnTypes o.op)) b (fun k _ => enter respond M k) b
      (Nat.le_refl _) phase >>= resume respond M m f env o os name).run s (.error (r, mt)) := by
  rcases (TraceM.run_except_bind _ _ _ _).1 h with
    ⟨a, t, s', e', hx, hf, he⟩ | ⟨_, _, _, -, he⟩ | ⟨r', t', hx, he⟩
  · refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨a, t, s', e', hx, ?_, he⟩)
    cases a with
    | fuelExhausted => exact hf
    | ret p =>
      obtain ⟨vs, k⟩ := p
      have hk := exchange_left_le _ _ b phase s vs k t s' hx
      rw [resume_le respond M hk] at hf
      rw [resume_le respond M (Nat.le_trans hk hb)]
      exact hf
  · cases he
  · exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r', t', hx, he⟩))

/-- UB of the configuration that a move goes on to is UB of the
configuration, after the move's marked trace. -/
theorem CCfg.Move.ub
    {c c₁ : CCfg d N w} {t : List (Step A)} {F : Nat}
    (h : CCfg.Move respond M c c₁ t F) {n : Nat} {r : String} {mt₁ : List (Step A)}
    (h₁ : c₁.ub respond M n r mt₁) : ∃ n', c.ub respond M n' r (t ++ mt₁) := by
  unfold CCfg.ub at h₁ ⊢
  cases h with
  | denote hreg hargs hT hc hx hlen =>
    exact ⟨n + 1, (head_iff respond (TraceEnd.notStuck_error _ _)).2 (.denote hreg hargs hT hc hx hlen h₁)⟩
  | goto hreg hargs hT hos hx hj hc =>
    exact ⟨n + 1, (head_iff respond (TraceEnd.notStuck_error _ _)).2 (.goto hreg hargs hT hos hc hx hj h₁)⟩
  | @enter f env o os s s₁ args δ sym ts cargs t₀ g body genv t₁ s₂ env₁ hreg hargs hT hc hg hen hE =>
    refine ⟨n + (δ - 0) + 1, ?_⟩
    rw [List.append_assoc]
    refine selectedPath respond (out := .error (r, t₁ ++ mt₁)) hreg hargs hT (hc.at n) ?_
    rw [dispatch_func respond M hg]
    exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t₁ ++ mt₁,
      enter_of_enters_ub respond hen hE h₁, rfl⟩))
  | @tail f env o os s s₁ args δ sym ts cargs t₀ g body genv t₁ s₂ env₁ hreg hargs hT hos hc hg hgr hen
      hE =>
    obtain ⟨args', he, rfl⟩ := hE
    rw [List.append_assoc]
    exact ⟨_, (head_iff respond (TraceEnd.notStuck_error _ _)).2
      (.tail hreg hargs hT hos (hc.at n) hg hgr hen
        (Func.tailBody_iff.2 (.inr ⟨args', t₁, s₂, _, he, h₁, rfl⟩)))⟩
  | @ret f env o os s s₁ s₂ args δ sym ts cargs t₀ g U k vs t hreg hargs hT hc hg hx hty hlen =>
    have hup := enter_up respond M n U g cargs.toDVals _ _ hx trivial
    have hrest := runOps_up (min (k + n) (U + n) - n) respond M n f _ os _ _ h₁ trivial
    rw [Nat.add_sub_cancel' (by omega)] at hrest
    refine ⟨U + n + (δ - 0) + 1, ?_⟩
    rw [List.append_assoc]
    refine selectedPath respond (out := .error (r, t ++ mt₁)) hreg hargs hT (hc.at (U + n)) ?_
    rw [dispatch_func respond M hg]
    refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (vs, k + n), t, s₂, .error (r, mt₁), hup, ?_, rfl⟩)
    rw [resume_ret respond M _ _ f env _ o os sym vs hty (Env.bind_ok _ _ hlen)]
    exact hrest
  | @request f env o os s s₁ args δ sym ts cargs t₀ hreg hargs hT hc hg hd hm =>
    refine ⟨n + (δ - 0) + 1, selectedPath respond (out := .error (r, mt₁)) hreg hargs hT (hc.at n) ?_⟩
    rw [dispatch_decl respond M hg hd hm]
    exact h₁
  | @frame f env o os s s₁ args δ sym ts cargs t₀ e slots t₁ s₂ args' t₂ s₃ hreg hargs hT hc hg hd he hm
      hs ha =>
    refine ⟨n + (δ - 0) + 1, ?_⟩
    rw [List.append_assoc]
    refine selectedPath respond (out := .error (r, (t₁ ++ t₂) ++ mt₁)) hreg hargs hT (hc.at n) ?_
    exact dispatch_framed_bind respond M hg hd he hm hs ha (E := .error (r, mt₁)) h₁
  | @finish f env o os name ts phase s s₁ vs t hresp hty hlen =>
    refine ⟨n, ?_⟩
    simp only [CCfg.body, CCfg.state] at h₁ ⊢
    refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (vs, n), t, s₁, .error (r, mt₁), ?_, ?_, rfl⟩)
    · rw [exchange.eq_def]
      refine (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨.finish vs, t, s₁, .ok (.ok (.ret (vs, n)), [], s₁), hresp,
        (TraceM.run_except_pure _ _ _).2 rfl, ?_⟩)
      simp [TraceEnd.after]
    · rw [resume_ret respond M _ _ f env _ o os name vs hty (Env.bind_ok _ _ hlen), Nat.min_self]
      exact h₁
  | @callback f env o os name ts phase s s₁ g vs t body genv t₁ s₂ env₁ hresp hen hE =>
    refine ⟨n, ?_⟩
    simp only [CCfg.body, CCfg.state] at h₁ ⊢
    rw [List.append_assoc]
    refine (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t ++ (t₁ ++ mt₁), ?_, rfl⟩))
    rw [exchange.eq_def]
    refine (TraceM.run_lift_bind _ _ _ _).2
      (.inl ⟨.invoke g vs, t, s₁, .error (r, t₁ ++ mt₁), hresp, ?_, rfl⟩)
    exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t₁ ++ mt₁,
      enter_of_enters_ub respond hen hE h₁, rfl⟩))
  | @back f env o os name ts phase s s₁ s₂ g vs ret t t' U k hresp hx =>
    have hup := enter_up respond M (n + 1) U g vs _ _ hx trivial
    rw [show U + (n + 1) = U + n + 1 by omega] at hup
    have hrest := CCfg.up respond M (min (k + (n + 1)) (U + n) - n)
      (.wait f env o os name ts (.returned ret) s₂) n _ _ h₁ trivial
    rw [Nat.add_sub_cancel' (by omega)] at hrest
    simp only [CCfg.body, CCfg.state] at hrest ⊢
    have hrest' := wait_ub_resume respond M (min (k + (n + 1)) (U + n)) (U + n + 1) (by omega) f env o os name ts _ hrest
    refine ⟨U + n + 1, ?_⟩
    rw [exchange.eq_def, bind_assoc, List.append_assoc]
    refine (TraceM.run_lift_bind _ _ _ _).2
      (.inl ⟨.invoke g vs, t, s₁, .error (r, t' ++ mt₁), hresp, ?_, rfl⟩)
    simp only [bind_assoc]
    refine (TraceM.run_except_bind _ _ _ _).2
      (.inl ⟨.ret (ret, k + (n + 1)), t', s₂, .error (r, mt₁), hup, ?_, rfl⟩)
    show ExceptT.run (exchange (respond M name ts (returnTypes o.op)) (U + n + 1) (fun k _ => CallInteraction.enter respond M k)
      (min (k + (n + 1)) (U + n)) _ (.returned ret) >>= resume respond M (U + n + 1) f env o os name) s₂ _
    rw [exchange_bound]
    exact hrest'

  | @frameFinish f env o os name ts as slots phase s s₁ s₂ vs ws t t' hresp hty hl hty' hlen =>
    refine ⟨n, ?_⟩
    simp only [CCfg.body, CCfg.state] at h₁ ⊢
    refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (ws, n), t ++ t', { s₂ with mem := s₂.mem.exit },
      .error (r, mt₁), framedCall_finish respond M hresp hty hl, ?_, rfl⟩)
    rw [resume_ret respond M _ _ f env _ o os name ws hty' (Env.bind_ok _ _ hlen), Nat.min_self]
    exact h₁
  | @frameCallback f env o os name ts as slots phase s s₁ g vs t body genv t₁ s₂ env₁ hresp hen hE =>
    refine ⟨n, ?_⟩
    rw [List.append_assoc]
    refine CCfg.framed_of_exchange respond M (E := .error (r, t ++ (t₁ ++ mt₁))) ?_ (fun _ _ _ h => nomatch h)
    rw [exchange.eq_def]
    refine (TraceM.run_lift_bind _ _ _ _).2
      (.inl ⟨.invoke g vs, t, s₁, .error (r, t₁ ++ mt₁), hresp, ?_, rfl⟩)
    exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t₁ ++ mt₁,
      enter_of_enters_ub respond hen hE h₁, rfl⟩))
  | @frameBack f env o os name ts as slots phase s s₁ s₂ g vs ret t t' U k hresp hx =>
    have hup := enter_up respond M (n + 1) U g vs _ _ hx trivial
    rw [show U + (n + 1) = U + n + 1 by omega] at hup
    have hrest := CCfg.up respond M (min (k + (n + 1)) (U + n) - n)
      (.framed f env o os name ts as slots (.returned ret) s₂) n _ _ h₁ trivial
    rw [Nat.add_sub_cancel' (by omega)] at hrest
    simp only [CCfg.body, CCfg.state] at hrest ⊢
    refine ⟨U + n + 1, run_after_bind (framedCall_back respond M hresp hup) _ (.error (r, mt₁)) ?_⟩
    exact (framed_resume respond M _ (U + n + 1) (by omega) f env o os name ts as slots _).2 hrest

end Koan.CallInteraction
