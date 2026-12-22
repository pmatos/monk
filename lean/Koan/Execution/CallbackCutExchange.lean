import Koan.Execution.CallbackSlow

/-!
# Cutting a returning exchange with the world

The return of a computation, cut to a smaller budget, is a return with as many
fewer steps left, or runs out of fuel after a prefix of its marked trace
(`CutRet`). Unlike `Cut`, it bounds the fuel by the steps of that prefix. An
exchange with the world cuts so when the functions it calls back do
(`exchange_cut_ret`).
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N : Type} [DecidableEq N] {w : N → Nat} [DialectDenote d (TraceM (Step A) (TraceState N w))]
  {respond : Respond d (TraceM (Step A) (TraceState N w))} {M : Module d} {W : Nat}

/-- The return of `ret` with `k` steps left after the marked trace `t` in the
state `s₁`, cut by `j` steps of fuel to a path of `x` from `s`: a return with
`j` fewer left, or running out of fuel after a prefix of `t` that meets
`P`. -/
def CutRet {V σ : Type} (x : Budget (Step A) σ (Result (V × Nat))) (j : Nat) (P : List (Step A) → Prop)
    (s : σ) (ret : V) (k : Nat) (t : List (Step A)) (s₁ : σ) : Prop :=
  (∃ k', k = k' + j ∧ x.run s (.ok (.ok (.ret (ret, k')), t, s₁))) ∨
  ∃ t₀ s₀, t₀ <+: t ∧ x.run s (.ok (.ok .fuelExhausted, t₀, s₀)) ∧ P t₀

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] in
/-- An exchange at equal budgets is the same. -/
theorem exchange_congr {m : Type → Type} [Monad m] {r : CallBoundary d → m (CallResponse d)}
    {ent : Nat → Func d → List (DVal d) → BodyResult d m} {a b : Nat} (h : a = b) (phase : CallBoundary d) :
    exchange r a (fun k _ => ent k) a (Nat.le_refl _) phase =
      exchange r b (fun k _ => ent k) b (Nat.le_refl _) phase := by
  subst h
  rfl

/-- A return of an exchange with the world, cut to a smaller budget, when the
returns of the functions it calls back cut so. -/
theorem exchange_cut_ret [HooksDefault d (TraceM (Step A) (TraceState N w))] (hone : OneStep respond)
    (hU : M.Unmarked) {name : Name} {ts rs : List d.Ty} (limit : Nat)
    (slow : ∀ n g vs s ret k t s₁,
      (enter respond M n g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁)) → n ≤ k + W * Step.ticks t)
    (ent : ∀ n, n ≤ limit → ∀ j g vs s ret k t s₁,
      (enter respond M (n + j) g vs).run s (.ok (.ok (.ret (ret, k)), t, s₁)) →
      CutRet (enter respond M n g vs) j (fun t₀ => n + 2 ≤ W * Step.ticks t₀ + W) s ret k t s₁) :
    ∀ n, n ≤ limit → ∀ j phase s ret k t s₁,
      (exchange (respond M name ts rs) (n + j) (fun k _ => enter respond M k) (n + j)
        (Nat.le_refl _) phase).run s (.ok (.ok (.ret (ret, k)), t, s₁)) →
      CutRet (exchange (respond M name ts rs) n (fun k _ => enter respond M k) n (Nat.le_refl _) phase) j
        (fun t₀ => n + 2 + W * phase.ticks ≤ W * Step.ticks t₀ + W) s ret k t s₁ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn j phase s ret k t s₁ h
    rw [exchange.eq_def] at h
    rcases (TraceM.run_lift_bind _ _ _ _).1 h with ⟨r, t₀, s', e', hr, hx, he⟩ | ⟨_, _, -, he⟩
    case inr => cases he
    obtain ⟨t₁, rfl, rfl⟩ := after_ret he
    have ht₀ := hone.response hr
    cases r with
    | finish vs =>
      cases (TraceM.run_except_pure _ _ _).1 hx
      refine .inl ⟨n, rfl, ?_⟩
      rw [exchange.eq_def]
      exact (TraceM.run_lift_bind _ _ _ _).2
        (.inl ⟨_, _, _, .ok (.ok (.ret (ret, n)), [], s₁), hr, (TraceM.run_except_pure _ _ _).2 rfl, rfl⟩)
    | invoke g vs =>
      rcases (TraceM.run_except_bind _ _ _ _).1 hx with
        ⟨a, t₂, s₂, e', hen, hr', he⟩ | ⟨_, _, _, -, he⟩ | ⟨_, _, -, he⟩
      case inr.inl => cases he
      case inr.inr => cases he
      obtain ⟨t₃, rfl, rfl⟩ := after_ret he
      cases a with
      | fuelExhausted => cases (TraceM.run_except_pure _ _ _).1 hr'
      | ret p =>
        obtain ⟨vals, i⟩ := p
        have hpos := enter_ret_pos hone hen
        have hup : i + Step.ticks t₂ ≤ n + j := enter_paced respond M (HooksNoStep.of_default inferInstance) hone hU _ _ _ _ _ hen
        rcases ent n hn _ _ _ _ _ _ _ _ hen with ⟨i', rfl, hen'⟩ | ⟨t₄, s₄, hp, hen', hb⟩
        · have hup' : i' + Step.ticks t₂ ≤ n := enter_paced respond M (HooksNoStep.of_default inferInstance) hone hU _ _ _ _ _ hen'
          have hlo := slow _ _ _ _ _ _ _ _ hen'
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hrest : (exchange (respond M name ts rs) (i' + j) (fun k _ => enter respond M k) (i' + j)
              (Nat.le_refl _) (.returned vals)).run s₂ (.ok (.ok (.ret (ret, k)), t₃, s₁)) := by
            obtain ⟨q, hq⟩ : ∃ q, m + 1 + j = q + 1 := ⟨m + j, by omega⟩
            rw [hq] at hr'
            replace hr' : (exchange (respond M name ts rs) (q + 1) (fun k _ => enter respond M k)
              (min (i' + j) q) (by omega) (.returned vals)).run s₂ (.ok (.ok (.ret (ret, k)), t₃, s₁)) := hr'
            rwa [exchange_bound, exchange_congr (Nat.min_eq_left (show i' + j ≤ q by omega))] at hr'
          have install : ∀ {e : CompletedEnd d (Step A) (TraceState N w)},
              (exchange (respond M name ts rs) i' (fun k _ => enter respond M k) i'
                (Nat.le_refl _) (.returned vals)).run s₂ e →
              (exchange (respond M name ts rs) (m + 1) (fun k _ => enter respond M k) (m + 1)
                (Nat.le_refl _) phase).run s ((e.after t₂).after t₀) := fun {e} he => by
            rw [exchange.eq_def]
            refine (TraceM.run_lift_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hr, ?_, rfl⟩)
            refine (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨_, _, _, _, hen', ?_, rfl⟩)
            show (exchange (respond M name ts rs) (m + 1) (fun k _ => enter respond M k)
              (min i' m) (by omega) (.returned vals)).run s₂ e
            rwa [exchange_bound, exchange_congr (Nat.min_eq_left (show i' ≤ m by omega))]
          rcases ih i' (by omega) (by omega) j _ _ _ _ _ _ hrest with ⟨k', rfl, h'⟩ | ⟨t₅, s₅, hp, h', hb⟩
          · exact .inl ⟨k', rfl, install h'⟩
          · refine .inr ⟨t₀ ++ (t₂ ++ t₅), s₅, (List.prefix_append_right_inj _).2
              ((List.prefix_append_right_inj _).2 hp), install h', ?_⟩
            simp only [CallBoundary.ticks, Nat.mul_zero] at hb
            dsimp only
            rw [Step.ticks_append, Step.ticks_append, Nat.mul_add, Nat.mul_add, ht₀]
            omega
        · refine .inr ⟨t₀ ++ t₄, s₄, (List.prefix_append_right_inj _).2 (hp.trans (List.prefix_append _ _)),
            ?_, ?_⟩
          · rw [exchange.eq_def]
            refine (TraceM.run_lift_bind _ _ _ _).2
              (.inl ⟨_, _, _, .ok (.ok .fuelExhausted, t₄, s₄), hr, ?_, rfl⟩)
            exact (TraceM.run_except_bind _ _ _ _).2 (.inl ⟨_, _, _, .ok (.ok .fuelExhausted, [], s₄), hen',
              (TraceM.run_except_pure _ _ _).2 rfl, by simp [TraceEnd.after]⟩)
          · dsimp only
            rw [Step.ticks_append, Nat.mul_add, ht₀]
            omega

end Koan.CallInteraction
