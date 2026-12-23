import Koan.Execution.CallbackSlow

/-!
# Cutting a returning exchange with the world

The return of a computation, cut to a smaller budget, is a return with as many
fewer steps left, or runs out of fuel after a prefix of its marked trace
(`CutRet`). Unlike `Cut`, it bounds the fuel by the steps of that prefix. An
interactive call cuts so when the world's rule does, a marked declaration's
frame included (`CutRet.interactCall`), an entered function when its body
does (`enter_cut_of`), and an exchange with the world when the functions it
calls back do (`exchange_cut_ret`).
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

omit [DialectCall d] in
/-- A return of an interactive call, cut to a smaller budget, when the
returns of the world's rule cut so, on every arguments and result types, and
the bound `P` on a prefix holds after slots and copies that show no step: a
marked declaration's frame keeps its trace and its fuel around the rule's. -/
theorem CutRet.interactCall (hooks : HooksNoStep A (TraceState N w) d)
    {apply : ExtRule d (Step A) N w} {name : Name} {ts : List d.Ty} {args : List (DVal d)}
    {rs : List d.Ty} {n n' j : Nat}
    {enter : (k : Nat) → k ≤ n → Func d → List (DVal d) →
      BodyResult d (TraceM (Step A) (TraceState N w))}
    {enter' : (k : Nat) → k ≤ n' → Func d → List (DVal d) →
      BodyResult d (TraceM (Step A) (TraceState N w))}
    {P : List (Step A) → Prop} (hP : ∀ t' t, Step.ticks t' = 0 → P t → P (t' ++ t))
    (hin : ∀ name args rs s ret k t s₁,
      (apply M name ts args rs n' enter').run s (.ok (.ok (.ret (ret, k)), t, s₁)) →
      CutRet (apply M name ts args rs n enter) j P s ret k t s₁)
    {s : TraceState N w} {ws : List (DVal d)} {k : Nat} {t : List (Step A)} {s₁ : TraceState N w}
    (h : (CallInteraction.interactCall apply M name ts args rs site n' enter').run s
      (.ok (.ok (.ret (ws, k)), t, s₁))) :
    CutRet (CallInteraction.interactCall apply M name ts args rs site n enter) j P s ws k t s₁ := by
  have hp := HooksNoStep.places hooks
  unfold CallInteraction.interactCall at h ⊢
  cases hx : M.externAt? name ts rs site with
  | none =>
    simp only [hx] at h ⊢
    exact hin _ _ _ _ _ _ _ _ h
  | some e =>
    simp only [hx] at h ⊢
    cases hm : e.marked with
    | false =>
      rw [Func.extCallAwait_unmarked hm] at h ⊢
      exact hin _ _ _ _ _ _ _ _ h
    | true =>
      generalize hE : (Except.ok (Except.ok (Result.ret (ws, k)), t, s₁) :
        TraceEnd (Step A) (TraceState N w) (Except Stuck (Result (List (DVal d) × Nat)))) = E at h
      cases (Func.extCallAwait_iff hm).1 h with
      | slotUB => cases hE
      | enterUB => cases hE
      | leaveUB => cases hE
      | mistyped => simp [stuck] at hE
      | answer hs he' ha hne =>
        rename_i e₁
        rcases e₁ with ⟨_, _⟩ | ⟨y, t₃, s₃⟩
        · simp [TraceEnd.after, Except.map] at hE
        · simp only [TraceEnd.after, Except.map, Except.ok.injEq, Prod.mk.injEq] at hE
          obtain ⟨rfl, -, -⟩ := hE
          exact absurd rfl (hne _ _ _)
      | @ret slots t₁ s₂ args' t₂ s₃ vs k₃ t₃ s₄ ws' t₄ s₅ hs he' ha hty hl =>
        simp only [Except.ok.injEq, Prod.mk.injEq, Result.ret.injEq] at hE
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hE
        have h₁ := hp.1 _ _ _ _ hs
        have h₂ := hp.2.1 _ _ _ _ he'
        simp only [TraceEnd.trace] at h₁ h₂
        rcases hin _ _ _ _ _ _ _ _ ha with ⟨k', rfl, ha'⟩ | ⟨t₀, s₀, hpre, ha', hP₀⟩
        · exact .inl ⟨k', rfl, (Func.extCallAwait_iff hm).2 (.ret hs he' ha' hty hl)⟩
        · have hpath := Func.ExtCallPath.answer (apply := apply) (enter := enter) hs he' ha'
            (fun _ _ _ h => nomatch h)
          simp only [TraceEnd.after, Except.map] at hpath
          refine .inr ⟨t₁ ++ (t₂ ++ t₀), _, ?_, (Func.extCallAwait_iff hm).2 hpath, ?_⟩
          · exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2
              (hpre.trans (List.prefix_append _ _)))
          · rw [← List.append_assoc]
            exact hP _ _ (by rw [Step.ticks_append, h₁, h₂]) hP₀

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
theorem exchange_cut_ret (hooks : HooksNoStep A (TraceState N w) d) (hone : OneStep respond)
    {name : Name} {ts rs : List d.Ty} (limit : Nat)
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
        have hpos := enter_ret_pos hooks hone hen
        have hup : i + Step.ticks t₂ ≤ n + j := enter_paced respond M hooks hone _ _ _ _ _ hen
        rcases ent n hn _ _ _ _ _ _ _ _ hen with ⟨i', rfl, hen'⟩ | ⟨t₄, s₄, hp, hen', hb⟩
        · have hup' : i' + Step.ticks t₂ ≤ n := enter_paced respond M hooks hone _ _ _ _ _ hen'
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
