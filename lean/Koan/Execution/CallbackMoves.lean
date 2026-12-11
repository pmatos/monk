import Koan.Execution.ExternalCallPlaces
import Koan.Execution.CallbackCfg
import Koan.Execution.CallbackSites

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
    {g : Func d} (hg : M.func? sym = some g) :
    dispatch respond M n sym ts vs rs = enter respond M n g vs := by
  simp only [dispatch, hg]

/-- A call of a declaration dispatches to an exchange with the world. -/
theorem dispatch_decl {n : Nat} {sym : Name} {ts : List d.Ty} {vs : List (DVal d)} {rs : List d.Ty}
    (hU : M.Unmarked) (hg : M.func? sym = none) (hd : M.declares sym ts rs = true) :
    dispatch respond M n sym ts vs rs =
      exchange (respond M sym ts rs) n (fun k _ => enter respond M k) n (Nat.le_refl _) (.invoke vs) := by
  simp only [dispatch, hg, hd, ite_true,
    CallInteraction.interactCall_unmarked (m := TraceM (Step A) (TraceState N w)) hU]

/-- More fuel lets a resumed caller return with as many more steps left. -/
theorem resume_up (j n : Nat) (f : Func d) (env : Env d) (o : Operation d) (os : List (Operation d))
    (name : Name) (vs : List (DVal d)) (k : Nat) (hU : M.Unmarked) :
    Up j (resume respond M n f env o os name (.ret (vs, k)))
      (resume respond M (n + j) f env o os name (.ret (vs, k + j))) := by
  by_cases hty : vs.map (·.1) = returnTypes o.op
  · simp only [resume, hty, ite_true, Nat.add_min_add_right]
    apply Up.bind
    intro env'
    exact runOps_up j respond M hU _ f env' os
  · simp only [resume, hty, ite_false]
    split <;> exact Up.stuck _ _ _

/-- More fuel lets an entered function return with as many more steps left. -/
theorem enter_up [HooksDefault d (TraceM (Step A) (TraceState N w))]
    (j k : Nat) (g : Func d) (vs : List (DVal d)) (hU : M.Unmarked) :
    Up j (enter respond M k g vs) (enter respond M (k + j) g vs) := by
  intro s e path done
  obtain ⟨body, genv, e₁, hen, hp, rfl⟩ := (enter_iff respond done.notStuck).1 path
  exact (enter_iff respond (done.addLeft j).notStuck).2 ⟨body, genv, _, hen,
    runOps_up j respond M hU k g genv body _ _ hp done.of_exit, TraceEnd.addLeft_exit _ _⟩

/-- More fuel lets a configuration's program return with as many more steps
left, after the same acts, and leaves its UB as it is. -/
theorem CCfg.up [HooksDefault d (TraceM (Step A) (TraceState N w))]
    (j : Nat) (c : CCfg d N w) (n : Nat) (hU : M.Unmarked) :
    Up j (c.body respond M n) (c.body respond M (n + j)) := by
  cases c with
  | run f env os s => exact runOps_up j respond M hU n f env os
  | wait f env o os name ts phase s =>
    exact Up.bindResult (exchange_up j _ (enter respond M) n (fun k _ g vs => enter_up respond M j k g vs hU)
      n (Nat.le_refl _) phase)
      (fun vs k => resume_up respond M j n f env o os name vs k hU) rfl

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DecidableEq N]
  [DialectDenote d (TraceM (Step A) (TraceState N w))] in
/-- An exchange returns with at most the steps of fuel it was given. -/
theorem exchange_left_le (r : CallBoundary d → TraceM (Step A) (TraceState N w) (CallResponse d))
    (ent : Nat → Func d → List (DVal d) → BodyResult d (TraceM (Step A) (TraceState N w))) :
    ∀ n phase s (vs : List (DVal d)) k t s',
      (exchange r n (fun k _ => ent k) n (Nat.le_refl _) phase).run s (.ok (.ok (.ret (vs, k)), t, s')) →
      k ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro phase s vs k t s' h
    rw [exchange.eq_def] at h
    rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨resp, t₁, s₁, e₁, -, h₁, he⟩ | ⟨_, _, -, he⟩
    · cases resp with
      | finish vs' =>
        cases (TraceM.run_except_pure _ _ _).1 h₁
        simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at he
        omega
      | invoke g vs' =>
        rcases (TraceM.run_except_bind _ _ _ _).1 h₁ with
          ⟨out, t₂, s₂, e₂, -, h₂, rfl⟩ | ⟨_, _, _, -, rfl⟩ | ⟨_, _, -, rfl⟩
        · cases out with
          | fuelExhausted =>
            cases (TraceM.run_except_pure _ _ _).1 h₂
            simp [TraceEnd.after] at he
          | ret p =>
            obtain ⟨ret, k₁⟩ := p
            cases n with
            | zero =>
              cases (TraceM.run_except_pure _ _ _).1 h₂
              simp [TraceEnd.after] at he
            | succ m =>
              rcases e₂ with ⟨_, _⟩ | ⟨y, t₃, s₃⟩
              · simp [TraceEnd.after] at he
              · simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, -, -⟩ := he
                have h₂ : (exchange r (m + 1) (fun k _ => ent k) (min k₁ m) (by omega) (.returned ret)).run
                    s₂ (.ok (.ok (.ret (vs, k)), t₃, s₃)) := h₂
                rw [exchange_bound] at h₂
                have := ih (min k₁ m) (by omega) _ _ _ _ _ _ h₂
                omega
        · simp [TraceEnd.after] at he
        · simp [TraceEnd.after] at he
    · simp at he

/-- A resumed caller runs the same at any fuel at least the steps its
callee returned with. -/
theorem resume_le {n k : Nat} (hk : k ≤ n) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (name : Name) (vs : List (DVal d)) :
    resume respond M n f env o os name (.ret (vs, k)) = resume respond M k f env o os name (.ret (vs, k)) := by
  simp only [resume, Nat.min_eq_left hk, Nat.min_self]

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
theorem CCfg.Move.ub [HooksDefault d (TraceM (Step A) (TraceState N w))]
    {c c₁ : CCfg d N w} {t : List (Step A)} {F : Nat} (hU : M.Unmarked)
    (h : CCfg.Move respond M c c₁ t F) {n : Nat} {r : String} {mt₁ : List (Step A)}
    (h₁ : c₁.ub respond M n r mt₁) : ∃ n', c.ub respond M n' r (t ++ mt₁) := by
  unfold CCfg.ub at h₁ ⊢
  cases h with
  | denote hreg hargs hT hc hx hlen =>
    exact ⟨n + 1, (head_iff respond (TraceEnd.notStuck_error _ _)).2 (.denote hreg hargs hT hc hx hlen h₁)⟩
  | goto hreg hargs hT hos hx hj hc =>
    exact ⟨n + 1, (head_iff respond (TraceEnd.notStuck_error _ _)).2 (.goto hreg hargs hT hos hc hx hj h₁)⟩
  | @enter f env o os s s₁ args δ sym ts cargs t₀ g body genv hreg hargs hT hc hg hen =>
    refine ⟨n + (δ - 0) + 1, selectedPath respond (out := .error (r, mt₁)) hreg hargs hT (hc.at n) ?_⟩
    rw [dispatch_func respond M hg]
    exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, mt₁,
      (enter_iff respond (TraceEnd.notStuck_error _ _)).2 ⟨_, _, _, hen, h₁, rfl⟩, rfl⟩))
  | tail hreg hargs hT hos hc hg hgr hen =>
    exact ⟨_, (head_iff respond (TraceEnd.notStuck_error _ _)).2
      (.tail hreg hargs hT hos (hc.at n) hg hgr hen ((Func.tailBody_traceRun_default hen).2 h₁))⟩
  | @ret f env o os s s₁ s₂ args δ sym ts cargs t₀ g U k vs t hreg hargs hT hc hg hx hty hlen =>
    have hup := enter_up respond M n U g cargs.toDVals hU _ _ hx trivial
    have hrest := runOps_up (min (k + n) (U + n) - n) respond M hU n f _ os _ _ h₁ trivial
    rw [Nat.add_sub_cancel' (by omega)] at hrest
    refine ⟨U + n + (δ - 0) + 1, ?_⟩
    rw [List.append_assoc]
    refine selectedPath respond (out := .error (r, t ++ mt₁)) hreg hargs hT (hc.at (U + n)) ?_
    rw [dispatch_func respond M hg]
    refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨.ret (vs, k + n), t, s₂, .error (r, mt₁), hup, ?_, rfl⟩)
    rw [resume_ret respond M _ _ f env _ o os sym vs hty (Env.bind_ok _ _ hlen)]
    exact hrest
  | @request f env o os s s₁ args δ sym ts cargs t₀ hreg hargs hT hc hg hd =>
    refine ⟨n + (δ - 0) + 1, selectedPath respond (out := .error (r, mt₁)) hreg hargs hT (hc.at n) ?_⟩
    rw [dispatch_decl respond M hU hg hd]
    exact h₁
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
  | @callback f env o os name ts phase s s₁ g vs t body genv hresp hen =>
    refine ⟨n, ?_⟩
    simp only [CCfg.body, CCfg.state] at h₁ ⊢
    refine (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, t ++ mt₁, ?_, rfl⟩))
    rw [exchange.eq_def]
    refine (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨.invoke g vs, t, s₁, .error (r, mt₁), hresp, ?_, rfl⟩)
    exact (TraceM.run_except_bind _ _ _ _).2 (.inr (.inr ⟨r, mt₁,
      (enter_iff respond (TraceEnd.notStuck_error _ _)).2 ⟨_, _, _, hen, h₁, rfl⟩, rfl⟩))
  | @back f env o os name ts phase s s₁ s₂ g vs ret t t' U k hresp hx =>
    have hup := enter_up respond M (n + 1) U g vs hU _ _ hx trivial
    rw [show U + (n + 1) = U + n + 1 by omega] at hup
    have hrest := CCfg.up respond M (min (k + (n + 1)) (U + n) - n)
      (.wait f env o os name ts (.returned ret) s₂) n hU _ _ h₁ trivial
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

end Koan.CallInteraction
