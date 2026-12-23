import Koan.Execution.CallbackCutRet
import Koan.Execution.CallbackMoveFinite
import Koan.Execution.TraceGood

/-!
# A move of a callback run that infinitely many paths take

A configuration whose run shows a stream at unboundedly many budgets (`TGood`)
has a move after which the next configuration does too (`CCfg.good_move`). The
proof is that of `TGood.move`: infinitely many paths take one of finitely many
short moves, or call one function that returns. When its returns show
unboundedly many steps, the move enters the function. When they show at most
`J`, each is a return at the one budget `W * (J + 1)`, of which there are
finitely many. A function that the world calls back is treated as the callee
of a call.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {E Ans N : Type} [DecidableEq N] {w : N → Nat}
  [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState N w))]
  {respond : Respond d (TraceM (Step (Act E Ans)) (TraceState N w))} {M : Module d}

/-- When the function a configuration calls returns with at most `J` steps
of trace from some point on, one of its returns occurs at unboundedly many
budgets: the configuration goes on by that return's `back` move, and the
successor's run shows the stream after the move's acts. -/
theorem CCfg.select_back (hooks : HooksNoStep (Act E Ans) (TraceState N w) d) {c : CCfg d N w}
    {T : Nat → Option (Act E Ans)} {K : Nat → Nat} (hone : OneStep respond) (hfin : Finite respond) (hU : M.Unmarked)
    {W : Nat} (hW : ∀ os c, M.CallChain os c → c + 2 ≤ W)
    {δ : Nat} {t₀ : List (Step (Act E Ans))} {s₁ : TraceState N w} {g : Func d}
    {vs : List (DVal d)}
    (hκ : ∀ m₂, ∃ m, m₂ ≤ m ∧ ∃ n mt, c.exh respond M n mt ∧ m + 2 ≤ n ∧
      TGood.Sees T K m mt ∧ c.Calls respond M δ t₀ s₁ g vs ∧
      ∃ U ret k t s₂ mt₁, n - 1 - δ ≤ U ∧
        (CallInteraction.enter respond M U g vs).run s₁ (.ok (.ok (.ret (ret, k)), t, s₂)) ∧
        (∀ U' k', (CallInteraction.enter respond M U' g vs).run s₁
          (.ok (.ok (.ret (ret, k')), t, s₂)) →
          CCfg.Move respond M c (c.after ret s₂) (t₀ ++ t) (U' + δ + 1)) ∧
        (c.after ret s₂).exh respond M (min k (n - 1 - δ)) mt₁ ∧ mt = t₀ ++ t ++ mt₁)
    {J : Nat} {m₁ : Nat}
    (hJb : ∀ {m n mt} {U : Nat} {ret : List (DVal d)} {k : Nat}
      {t : List (Step (Act E Ans))} {s₂ : TraceState N w} {mt₁ : List (Step (Act E Ans))},
      m₁ ≤ m → c.exh respond M n mt → m + 2 ≤ n → TGood.Sees T K m mt →
      (CallInteraction.enter respond M U g vs).run s₁ (.ok (.ok (.ret (ret, k)), t, s₂)) →
      (c.after ret s₂).exh respond M (min k (n - 1 - δ)) mt₁ → mt = t₀ ++ t ++ mt₁ →
      Step.ticks t ≤ J) :
    ∃ c₁ t F, CCfg.Move respond M c c₁ t F ∧
      TGood (c₁.exh respond M) (Stream.drop T (Step.actsOf t).length)
        (Stream.dropK K (Step.actsOf t).length (Step.ticks t)) ∧
      Stream.Cons T (Step.actsOf t) ∧
      ∀ x, Stream.Avail T (x + (Step.actsOf t).length) →
        K (x + (Step.actsOf t).length) < Step.ticks t → x = 0 := by
  let U₀ := W * (J + 1)
  let Wm : Nat → Nat → List (Step (Act E Ans)) → Prop := fun m n mt =>
    c.exh respond M n mt ∧ m + 2 ≤ n ∧ TGood.Sees T K m mt
  let ans : Nat → Option Ans := fun i => (T i).map Act.answer
  have agree : ∀ {m n mt} {t mt₁}, c.exh respond M n mt → m + 2 ≤ n →
      TGood.Sees T K m mt → mt = t ++ mt₁ → Act.Agrees ans (Step.actsOf t) :=
    fun hx hn hs he => (hs.1.agrees).of_prefix (Step.actsOf_prefix (he ▸ List.prefix_append _ _))
  obtain ⟨C, hC⟩ := enter_finite (M := M) hfin hU U₀ g vs s₁ fun i => ans ((Step.actsOf t₀).length + i)
  let Ret : Nat → Result (List (DVal d) × Nat) × List (Step (Act E Ans)) × TraceState N w → Prop := fun m x =>
    ∃ n mt ret k k' t s₂ mt₁, Wm m n mt ∧
      n - 1 - δ ≤ k + U₀ ∧
      (CallInteraction.enter respond M U₀ g vs).run s₁ (.ok (.ok (.ret (ret, k')), t, s₂)) ∧
      CCfg.Move respond M c (c.after ret s₂) (t₀ ++ t) (U₀ + δ + 1) ∧
      (c.after ret s₂).exh respond M (min k (n - 1 - δ)) mt₁ ∧ mt = t₀ ++ t ++ mt₁ ∧
      x = (.ret (ret, k'), t, s₂)
  obtain ⟨x, -, hx⟩ := List.exists_often_of_mem (L := C) (Q := Ret) fun m₂ => by
    obtain ⟨m, hm, n, mt, hx', hn, hs, hcall, U, ret, k, t, s₂, mt₁, hnU, hr, hmv, heh, he⟩ :=
    -- unwrap the inlined `Wm` triple
      hκ (max m₂ (max m₁ (U₀ + δ)))
    have hJt : Step.ticks t ≤ J := hJb (by omega) hx' hn hs hr heh he
    obtain ⟨j, rfl⟩ : ∃ j, U = U₀ + j := ⟨U - U₀, by omega⟩
    have hag := (Act.agrees_actsOf_append (agree hx' hn hs he)).2
    rcases enter_cut_ret hooks hone hW hU hr with ⟨k', rfl, hcut⟩ | ⟨t₁, -, hp, -, hb⟩
    · exact ⟨m, by omega, _, hC _ _ _ hcut hag, n, mt, ret, k' + j, k', t, s₂, mt₁,
        ⟨hx', hn, hs⟩, by omega, hcut, hmv _ _ hcut, heh, he, rfl⟩
    · obtain ⟨r, rfl⟩ := hp
      rw [Step.ticks_append] at hJt
      have hle : W * (Step.ticks t₁ + 1) ≤ W * (J + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ W (Step.ticks t₁)] at hle
      dsimp only [U₀] at hb
      omega
  obtain ⟨_, -, _, _, ret, _, k', t, s₂, _, -, -, -, hmv, -, -, rfl⟩ := hx 0
  refine ⟨c.after ret s₂, t₀ ++ t, U₀ + δ + 1, hmv, TGood.after fun i B => ?_⟩
  obtain ⟨m, hm, n, mt, ret', k, k'', t', s₂', mt₁, hWm, hk, -, -, hx', rfl, hxe⟩ :=
    hx (i + (Step.actsOf (t₀ ++ t)).length + B + U₀ + δ)
  simp only [Prod.mk.injEq, Result.ret.injEq] at hxe
  obtain ⟨⟨rfl, -⟩, rfl, rfl⟩ := hxe
  exact ⟨_, by have := hWm.2.1; omega, mt₁, hx', hWm.2.2.mono (by omega)⟩

/-- A configuration whose run shows a stream at unboundedly many budgets, for
each number of acts, goes on by a move to a configuration whose run shows the
stream after the move's acts, with deadlines less its steps. The move shows the
stream's first acts, and each deadline after them is at least its steps. -/
theorem CCfg.good_move (hsil : HooksSilent (Step (Act E Ans)) (TraceState N w) d)
    (hone : OneStep respond) (hfin : Finite respond) (hU : M.Unmarked) {c : CCfg d N w}
    {T : Nat → Option (Act E Ans)} {K : Nat → Nat} (h : TGood (c.exh respond M) T K) :
    ∃ c₁ t F, CCfg.Move respond M c c₁ t F ∧
      TGood (c₁.exh respond M) (Stream.drop T (Step.actsOf t).length)
        (Stream.dropK K (Step.actsOf t).length (Step.ticks t)) ∧
      Stream.Cons T (Step.actsOf t) ∧
      ∀ x, Stream.Avail T (x + (Step.actsOf t).length) →
        K (x + (Step.actsOf t).length) < Step.ticks t → x = 0 := by
  have hooks := HooksSilent.noStep hsil
  let ans : Nat → Option Ans := fun i => (T i).map Act.answer
  -- For each `m`, a path above `m` that sees the stream for `m` acts.
  let Wm : Nat → Nat → List (Step (Act E Ans)) → Prop := fun m n mt =>
    c.exh respond M n mt ∧ m + 2 ≤ n ∧ TGood.Sees T K m mt
  have agree : ∀ {m n mt} {t mt₁ : List (Step (Act E Ans))}, Wm m n mt → mt = t ++ mt₁ →
      Act.Agrees ans (Step.actsOf t) := fun hW he =>
    (hW.2.2.1.agrees).of_prefix (Step.actsOf_prefix (he ▸ List.prefix_append _ _))
  let One : Nat → CCfg d N w × List (Step (Act E Ans)) → Prop := fun m p =>
    ∃ n mt mt₁ F, Wm m n mt ∧ CCfg.Move respond M c p.1 p.2 F ∧ F ≤ 2 ∧ F ≤ n ∧
      p.1.exh respond M (n - F) mt₁ ∧ mt = p.2 ++ mt₁
  by_cases hI : ∀ m₀, ∃ m, m₀ ≤ m ∧ ∃ p, One m p
  · -- Infinitely many paths go on by a move of at most two steps of fuel.
    obtain ⟨L, hL⟩ := CCfg.moves_finite (M := M) hfin hU c ans
    obtain ⟨⟨c₁, t⟩, -, hof⟩ := List.exists_often_of_mem (L := L) (Q := One) fun m₀ => by
      obtain ⟨m, hm, p, n, mt, mt₁, F, hW, hmv, hF, hFn, hx, he⟩ := hI m₀
      exact ⟨m, hm, p, hL _ ⟨F, hmv, hF, agree hW he⟩, n, mt, mt₁, F, hW, hmv, hF, hFn, hx, he⟩
    obtain ⟨_, -, _, _, _, F₀, -, hmv, -, -, -, -⟩ := hof 0
    refine ⟨c₁, t, F₀, hmv, TGood.after fun k B => ?_⟩
    obtain ⟨m, hm, n, mt, mt₁, F, hW, -, hF, -, hx, rfl⟩ := hof (k + (Step.actsOf t).length + B)
    exact ⟨n - F, by have := hW.2.1; omega, mt₁, hx, hW.2.2.mono (by omega)⟩
  -- From some `m₀` on, no path goes on by such a move: each calls a function that returns.
  obtain ⟨m₀, hm₀⟩ := Classical.not_forall.1 hI
  let Via : Nat → Nat × List (Step (Act E Ans)) × TraceState N w × Func d × List (DVal d) → Prop := fun m κ =>
    ∃ n mt, Wm m n mt ∧ c.Calls respond M κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 κ.2.2.2.2 ∧
      ∃ U ret k t s₂ mt₁, n - 1 - κ.1 ≤ U ∧
        (enter respond M U κ.2.2.2.1 κ.2.2.2.2).run κ.2.2.1 (.ok (.ok (.ret (ret, k)), t, s₂)) ∧
        (∀ U k', (enter respond M U κ.2.2.2.1 κ.2.2.2.2).run κ.2.2.1 (.ok (.ok (.ret (ret, k')), t, s₂)) →
          CCfg.Move respond M c (c.after ret s₂) (κ.2.1 ++ t) (U + κ.1 + 1)) ∧
        (c.after ret s₂).exh respond M (min k (n - 1 - κ.1)) mt₁ ∧ mt = κ.2.1 ++ t ++ mt₁
  -- One call is taken by infinitely many.
  obtain ⟨Lκ, hLκ⟩ := CCfg.calls_finite (M := M) hfin c ans
  obtain ⟨⟨δ, t₀, s₁, g, vs⟩, -, hκ⟩ := List.exists_often_of_mem (L := Lκ) (Q := Via) fun m₂ => by
    obtain ⟨n, hn, mt, hx, hs⟩ := h (max m₂ m₀) (max m₂ m₀ + 2)
    have hW : Wm (max m₂ m₀) n mt := ⟨hx, hn, hs⟩
    rcases CCfg.exh_succ hU hx with ⟨c₁, t, mt₁, F, hmv, hF, hFn, hx, he⟩ | hc | hn
    · exact absurd ⟨_, Nat.le_max_right _ _, (c₁, t), n, mt, mt₁, F, hW, hmv, hF, hFn, hx, he⟩ hm₀
    · obtain ⟨δ, t₀, s₁, g, vs, hcall, hδ, ret, k, t, s₂, mt₁, hr, hmv, hx, he⟩ := hc
      exact ⟨_, Nat.le_max_left _ _, (δ, t₀, s₁, g, vs),
        hLκ _ ⟨hcall, agree (t := t₀) (mt₁ := t ++ mt₁) hW (he.trans (List.append_assoc _ _ _))⟩,
        n, mt, hW, hcall, _, ret, k, t, s₂, mt₁, by dsimp only; omega, hr, hmv, hx, he⟩
    · omega
  dsimp only [Via] at hκ
  obtain ⟨_, -, _, _, -, hcall, _, _, _, _, _, _, -, hret, -⟩ := hκ 0
  obtain ⟨body, genv, -, -, -, -, -, hen, -, -⟩ := enter_ret_inv hooks hret
  obtain ⟨W, -, hW⟩ := M.exists_callBound
  by_cases hUnb : ∀ J m₁, ∃ m, m₁ ≤ m ∧ ∃ n mt U ret k t s₂ mt₁, Wm m n mt ∧
      (enter respond M U g vs).run s₁ (.ok (.ok (.ret (ret, k)), t, s₂)) ∧
      mt = t₀ ++ t ++ mt₁ ∧ J < Step.ticks t
  · -- The function's returns show unboundedly many steps: enter it, by one
    -- of its finitely many entries that infinitely many paths take.
    obtain ⟨Le, hLe⟩ := Func.TEnters.finite hfin.hooks g vs s₁ fun i => ans ((Step.actsOf t₀).length + i)
    let Q : Nat → List (Step (Act E Ans)) × TraceState N w × Env d → Prop := fun m e =>
      Func.TEnters (Step (Act E Ans)) g vs s₁ e.1 e.2.1 e.2.2 ∧ ∃ n, m ≤ n ∧ ∃ mt₁,
        (CCfg.run g e.2.2 body e.2.1).exh respond M n mt₁ ∧
        TGood.Sees T K (m + (Step.actsOf (t₀ ++ e.1)).length) (t₀ ++ e.1 ++ mt₁)
    obtain ⟨e, -, hQ⟩ := List.exists_often_of_mem (L := Le) (Q := Q) fun m₀ => by
      let D := kmax K (m₀ + (Step.actsOf t₀).length)
      obtain ⟨m, hm, n, mt, U, ret, kr, t, s₂, mt₁, hWm, hx, rfl, hJ⟩ :=
        hUnb (W * (D + 1) + m₀) (m₀ + (Step.actsOf t₀).length)
      have hpace : kr + Step.ticks t ≤ U := enter_paced respond M hooks hone hU _ _ _ _ _ hx
      obtain ⟨j, rfl⟩ : ∃ j, U = W * (D + 1) + m₀ + j := ⟨U - (W * (D + 1) + m₀), by omega⟩
      rcases enter_cut_ret hooks hone hW hU hx with ⟨k', -, hx'⟩ | ⟨t₁, s₀, hp, hx', hb⟩
      · have : k' + Step.ticks t ≤ W * (D + 1) + m₀ := enter_paced respond M hooks hone hU _ _ _ _ _ hx'
        omega
      obtain ⟨body', genv', tE, s₃, env₁, t₂, hen', hE, hb', rfl⟩ := enter_exh_inv hx'
      rw [hen] at hen'
      cases hen'
      obtain rfl := hE.silent hsil
      simp only [List.nil_append] at hp hb
      have hD : D < Step.ticks (t₀ ++ t₂) := by
        have hlt : W * (D + 1) < W * (Step.ticks t₂ + 1) := by
          rw [Nat.mul_succ W (Step.ticks t₂)]
          omega
        have := Nat.lt_of_mul_lt_mul_left hlt
        rw [Step.ticks_append]
        omega
      refine ⟨m₀, Nat.le_refl _, ([], s₃, env₁),
        hLe _ _ _ hE (fun i a h => by simp [Step.actsOf] at h), hE, _, Nat.le_add_left _ _, t₂, hb', ?_⟩
      simp only [List.append_nil]
      exact (hWm.2.2.mono hm).of_prefix
        ((List.prefix_append_right_inj t₀).2 hp |>.trans (List.prefix_append _ _)) hD
    obtain ⟨_, -, hE, -⟩ := hQ 0
    refine ⟨_, t₀ ++ e.1, _, hcall.enter hen hE, TGood.after fun k B => ?_⟩
    obtain ⟨m, hm, -, n, hn, mt₁, hx, hs⟩ := hQ (max k B)
    exact ⟨n, by omega, mt₁, hx, hs.mono (by omega)⟩
  -- The function's returns show at most `J` steps, from some `m₁` on.
  obtain ⟨J, hJ⟩ := Classical.not_forall.1 hUnb
  obtain ⟨m₁, hm₁⟩ := Classical.not_forall.1 hJ
  exact select_back (M := M) (T := T) (K := K) hooks hone hfin hU hW
    (fun m₂ => by
      obtain ⟨m, hm, n, mt, hWm, hcall, U, ret, k, t, s₂, mt₁, hnU, hr, hmv, heh, he⟩ := hκ m₂
      change c.exh respond M n mt ∧ m + 2 ≤ n ∧ TGood.Sees T K m mt at hWm
      exact ⟨m, hm, n, mt, hWm.1, hWm.2.1, hWm.2.2, hcall, U, ret, k, t, s₂, mt₁,
        hnU, hr, hmv, heh, he⟩)
    (J := J) (m₁ := m₁) (fun {m n mt U ret k t s₂ mt₁} hm hx hn hs hr heh he =>
      Nat.le_of_not_lt fun hlt => hm₁ ⟨m, hm, n, mt, U, ret, k, t, s₂, mt₁, ⟨hx, hn, hs⟩, hr, he, hlt⟩)

end Koan.CallInteraction
