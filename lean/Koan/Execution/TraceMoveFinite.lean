import Koan.Execution.TraceCallsFinite
import Koan.Execution.TraceEntersFinite

/-!
# Finitely many moves

When every op that runs by its own rule, every external call and every rule
that picks a callee has finitely many outcomes, given the world's answers, a
configuration has finitely many moves of at most two steps of fuel whose
acts agree with an answer stream (`TCfg.moves_finite`): the outcomes of its
first op or of its external call, the callee it may enter, and the returns
of a callee with one step of fuel, and the callee it may enter by a tail
call; and finitely many calls of a function of the module
(`TCfg.calls_finite`). A call or tail call whose callee is picked (#48)
calls one of finitely many symbols, after one of finitely many outcomes of
its rule (`Koan.Execution.TraceCallsFinite`).
-/

namespace Koan

open Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {M : Module d}

omit [DecidableEq Mem] in
/-- A list with an element related to infinitely many numbers has one element
related to infinitely many. -/
theorem List.exists_often_of_mem {α : Type} {Q : Nat → α → Prop} :
    ∀ {L : List α}, (∀ m, ∃ n, m ≤ n ∧ ∃ a ∈ L, Q n a) → ∃ a ∈ L, ∀ m, ∃ n, m ≤ n ∧ Q n a
  | [], h => by
    obtain ⟨_, _, _, ha, _⟩ := h 0
    cases ha
  | a :: L, h => by
    by_cases ha : ∀ m, ∃ n, m ≤ n ∧ Q n a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨m₀, hm₀⟩ := Classical.not_forall.1 ha
      obtain ⟨b, hb, hq⟩ := List.exists_often_of_mem (L := L) fun m => by
        obtain ⟨n, hn, x, hx, hQ⟩ := h (max m m₀)
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd ⟨n, Nat.le_trans (Nat.le_max_right _ _) hn, hQ⟩ hm₀
        · exact ⟨n, Nat.le_trans (Nat.le_max_left _ _) hn, x, hx, hQ⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hq⟩

/-! # Finitely many moves of one step -/

variable {E Ans : Type} [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step (Act E Ans)) (TraceState Mem unit))]

omit [DecidableEq Mem] [DialectCall d] [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState Mem unit))]
  [DialectExtCall d (TraceM (Step (Act E Ans)) (TraceState Mem unit))] in
/-- From each of finitely many calls, each of a symbol on arguments after
acts and in a traced state, a function of the module is entered in finitely
many ways whose acts agree with an answer stream, when it is entered in
finitely many ways from each (`enters`): each with the configuration it
goes on to, after the call's acts and the entry's. -/
theorem TCfg.entries_finite
    (enters : Func d → List (DVal d) → TraceState Mem unit → List (Step (Act E Ans)) →
      TraceState Mem unit → Env d → Prop)
    (hfinE : ∀ g args s (ans : Nat → Option Ans), ∃ L : List (List (Step (Act E Ans)) ×
      TraceState Mem unit × Env d), ∀ t s' env, enters g args s t s' env →
        Act.Agrees ans (Step.actsOf t) → (t, s', env) ∈ L)
    (Lk : List (Nat × List (Step (Act E Ans)) × TraceState Mem unit × Name × List (DVal d)))
    (ans : Nat → Option Ans) :
    ∃ L : List (TCfg d Mem unit × List (Step (Act E Ans))), ∀ κ ∈ Lk, ∀ (g : Func d) body genv t s'
      env, M.func? κ.2.2.2.1 = some g → g.enter κ.2.2.2.2 = .ok (body, genv) →
      enters g κ.2.2.2.2 κ.2.2.1 t s' env →
      Act.Agrees (fun i => ans ((Step.actsOf κ.2.1).length + i)) (Step.actsOf t) →
      ((⟨g, env, body, s'⟩ : TCfg d Mem unit), κ.2.1 ++ t) ∈ L := by
  obtain ⟨C, hC⟩ := List.exists_cover (L := Lk) (P := fun κ p =>
      ∃ (g : Func d) (body : List (Operation d)) (genv : Env d) (t : List (Step (Act E Ans)))
        (s' : TraceState Mem unit) (env : Env d),
        M.func? κ.2.2.2.1 = some g ∧ g.enter κ.2.2.2.2 = .ok (body, genv) ∧
        enters g κ.2.2.2.2 κ.2.2.1 t s' env ∧
        Act.Agrees (fun i => ans ((Step.actsOf κ.2.1).length + i)) (Step.actsOf t) ∧
        p = ((⟨g, env, body, s'⟩ : TCfg d Mem unit), κ.2.1 ++ t))
    fun κ _ => by
      cases hg : M.func? κ.2.2.2.1 with
      | none => exact ⟨[], fun _ ⟨_, _, _, _, _, _, h, _⟩ => by simp_all⟩
      | some g =>
      cases hen : g.enter κ.2.2.2.2 with
      | error _ => exact ⟨[], fun _ ⟨_, _, _, _, _, _, h, h', _⟩ => by simp_all⟩
      | ok p =>
      obtain ⟨L₁, hL₁⟩ := hfinE g κ.2.2.2.2 κ.2.2.1 fun i => ans ((Step.actsOf κ.2.1).length + i)
      refine ⟨L₁.map fun q => (⟨g, q.2.2, p.1, q.2.1⟩, κ.2.1 ++ q.1),
        fun p' ⟨g', body, genv, t, s', env, hg', hen', hE, hag, hp⟩ => ?_⟩
      cases hg'
      rw [hen] at hen'
      cases hen'
      exact hp ▸ List.mem_map.2 ⟨_, hL₁ _ _ _ hE hag, rfl⟩
  exact ⟨C, fun κ hκ g body genv t s' env hg hen hE hag =>
    hC _ hκ _ ⟨g, body, genv, t, s', env, hg, hen, hE, hag, rfl⟩⟩

/-- When every op that runs by its own rule, every external call and every
rule that picks a callee has finitely many outcomes, given the world's
answers, a configuration has finitely many moves of at most two steps of
fuel whose acts agree with an answer stream: the outcomes of its first op,
each with the configuration it goes on to; the outcomes of its external
call; the callee it may enter, by a call or a tail call; and the returns of
a callee with one step of fuel. -/
theorem TCfg.moves_finite (hooks : HooksStepFinite d E Ans (TraceState Mem unit))
    (hfin : OpsStepFinite d E Ans (TraceState Mem unit))
    (c : TCfg d Mem unit) (ans : Nat → Option Ans) :
    ∃ L : List (TCfg d Mem unit × List (Step (Act E Ans))), ∀ c₁ t F,
      TCfg.Move (Act E Ans) M c c₁ t F → F ≤ 2 → Act.Agrees ans (Step.actsOf t) → (c₁, t) ∈ L := by
  rcases c with ⟨f, env, os, s⟩
  cases os with
  | nil => exact ⟨[], fun c₁ t F h => by cases h⟩
  | cons o os =>
    cases hargs : env.operands (sig o.op) o.operands with
    | error _ =>
      refine ⟨[], fun c₁ t F h _ _ => ?_⟩
      cases h <;> simp_all
    | ok args =>
      have Ld : ∃ L : List (TCfg d Mem unit × List (Step (Act E Ans))),
          isTerminator o.op = false → callee? o.op = none →
          ∀ (rs : HVector toType (returnTypes o.op)) t s₁,
            DialectDenote.denote (m := TraceM (Step (Act E Ans)) (TraceState Mem unit)) o.op args s
              (.ok (rs, t, s₁)) → Act.Agrees ans (Step.actsOf t) →
            (⟨f, (o.results.map (·.1)).zip rs.toDVals ++ env, os, s₁⟩, t) ∈ L := by
        by_cases hk : isTerminator o.op = false ∧ callee? o.op = none
        · obtain ⟨L₀, hL₀⟩ := ((hfin.1 o.op hk.2 args).1 hk.1) s ans
          exact ⟨L₀.map fun p => (⟨f, (o.results.map (·.1)).zip p.1.toDVals ++ env, os, p.2.2⟩, p.2.1),
            fun _ _ rs t s₁ hx hag => List.mem_map.2 ⟨_, hL₀ _ _ _ hx hag, rfl⟩⟩
        · exact ⟨[], fun hT hc => absurd ⟨hT, hc⟩ hk⟩
      have Le : ∃ L : List (TCfg d Mem unit × List (Step (Act E Ans))),
          isTerminator o.op = true → callee? o.op = none → ∀ i t s₁ (b : Block d) env₁,
            DialectDenote.exit (m := TraceM (Step (Act E Ans)) (TraceState Mem unit)) o.op args s
              (.ok (.goto i, t, s₁)) → f.jump env o.succs i = .ok (b, env₁) →
            Act.Agrees ans (Step.actsOf t) → (⟨f, env₁, b.body, s₁⟩, t) ∈ L := by
        by_cases hT : isTerminator o.op = true ∧ callee? o.op = none
        · obtain ⟨L₀, hL₀⟩ := ((hfin.1 o.op hT.2 args).2 hT.1) s ans
          refine ⟨L₀.filterMap fun p => match p.1 with
            | .goto i => match f.jump env o.succs i with
              | .ok (b, env₁) => some (⟨f, env₁, b.body, p.2.2⟩, p.2.1)
              | .error _ => none
            | .ret => none, fun _ _ i t s₁ b env₁ hx hj hag => ?_⟩
          exact List.mem_filterMap.2 ⟨_, hL₀ _ _ _ hx hag, by simp [hj]⟩
        · exact ⟨[], fun h hc => absurd ⟨h, hc⟩ hT⟩
      obtain ⟨Lk, hLk⟩ := Func.TCallsAt.finite (M := M) hfin o args s ans
      have Lx : ∃ L : List (TCfg d Mem unit × List (Step (Act E Ans))),
          ∀ δ sym ts (cargs : HVector toType ts) t₀ s₁ (vs : List (DVal d)) t s₂,
            Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ →
            DialectExtCall.extCall (m := TraceM (Step (Act E Ans)) (TraceState Mem unit)) sym
              cargs.toDVals (returnTypes o.op) s₁ (.ok (vs, t, s₂)) →
            Act.Agrees ans (Step.actsOf (t₀ ++ t)) →
            (⟨f, (o.results.map (·.1)).zip vs ++ env, os, s₂⟩, t₀ ++ t) ∈ L := by
        obtain ⟨C, hC⟩ := List.exists_cover (L := Lk) (P := fun κ p => ∃ vs t s₂,
            DialectExtCall.extCall (m := TraceM (Step (Act E Ans)) (TraceState Mem unit))
              κ.2.2.2.1 κ.2.2.2.2 (returnTypes o.op) κ.2.2.1 (.ok (vs, t, s₂)) ∧
            Act.Agrees (fun i => ans ((Step.actsOf κ.2.1).length + i)) (Step.actsOf t) ∧
            p = ((⟨f, (o.results.map (·.1)).zip vs ++ env, os, s₂⟩ : TCfg d Mem unit), κ.2.1 ++ t))
          fun κ _ => by
            obtain ⟨L₁, hL₁⟩ := (hfin.2.1 κ.2.2.2.1 κ.2.2.2.2 (returnTypes o.op)) κ.2.2.1
              (fun i => ans ((Step.actsOf κ.2.1).length + i))
            exact ⟨L₁.map fun q => (⟨f, (o.results.map (·.1)).zip q.1 ++ env, os, q.2.2⟩,
              κ.2.1 ++ q.2.1), fun p ⟨vs, t, s₂, hx, hag, hp⟩ =>
                hp ▸ List.mem_map.2 ⟨_, hL₁ _ _ _ hx hag, rfl⟩⟩
        refine ⟨C, fun δ sym ts cargs t₀ s₁ vs t s₂ hc hx hag => ?_⟩
        obtain ⟨h₀, h₁⟩ := Act.agrees_actsOf_append hag
        exact hC _ (hLk _ _ _ _ _ _ hc h₀) _ ⟨vs, t, s₂, hx, h₁, rfl⟩
      have Lc : ∃ L : List (TCfg d Mem unit × List (Step (Act E Ans))),
          ∀ δ sym ts (cargs : HVector toType ts) t₀ s₁ (g : Func d) body genv t₁ s₂ env₁,
            Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ → M.func? sym = some g →
            g.enter cargs.toDVals = .ok (body, genv) →
            Func.TEnters (Step (Act E Ans)) g cargs.toDVals s₁ t₁ s₂ env₁ →
            Act.Agrees ans (Step.actsOf (t₀ ++ t₁)) →
            ((⟨g, env₁, body, s₂⟩ : TCfg d Mem unit), t₀ ++ t₁) ∈ L := by
        obtain ⟨C, hC⟩ := TCfg.entries_finite (M := M) _ (Func.TEnters.finite hooks) Lk ans
        refine ⟨C, fun δ sym ts cargs t₀ s₁ g body genv t₁ s₂ env₁ hc hg hen hE hag => ?_⟩
        obtain ⟨h₀, h₁⟩ := Act.agrees_actsOf_append hag
        exact hC _ (hLk _ _ _ _ _ _ hc h₀) _ _ _ _ _ _ hg hen hE h₁
      have Lr : ∃ L : List (TCfg d Mem unit × List (Step (Act E Ans))),
          ∀ δ sym ts (cargs : HVector toType ts) t₀ s₁ (g : Func d) body genv
            (vs : List (DVal d)) k t s₂,
            Func.TCallsAt M o args s δ sym ts cargs 0 t₀ s₁ → M.func? sym = some g →
            g.enter cargs.toDVals = .ok (body, genv) →
            Func.traceCall (Step (Act E Ans)) M 1 g cargs.toDVals body s₁ (.ok (.ok (.ret (vs, k)), t, s₂)) →
            Act.Agrees ans (Step.actsOf (t₀ ++ t)) →
            (⟨f, (o.results.map (·.1)).zip vs ++ env, os, s₂⟩, t₀ ++ t) ∈ L := by
        obtain ⟨C, hC⟩ := List.exists_cover (L := Lk) (P := fun κ p =>
            ∃ (g : Func d) (body : List (Operation d)) (genv : Env d) (vs : List (DVal d)) (k : Nat)
              (t : List (Step (Act E Ans))) (s₂ : TraceState Mem unit),
            M.func? κ.2.2.2.1 = some g ∧ g.enter κ.2.2.2.2 = .ok (body, genv) ∧
            Func.traceCall (Step (Act E Ans)) M 1 g κ.2.2.2.2 body κ.2.2.1
              (.ok (.ok (.ret (vs, k)), t, s₂)) ∧
            Act.Agrees (fun i => ans ((Step.actsOf κ.2.1).length + i)) (Step.actsOf t) ∧
            p = ((⟨f, (o.results.map (·.1)).zip vs ++ env, os, s₂⟩ : TCfg d Mem unit), κ.2.1 ++ t))
          fun κ _ => by
            cases hg : M.func? κ.2.2.2.1 with
            | none => exact ⟨[], fun _ ⟨_, _, _, _, _, _, _, h, _⟩ => by simp_all⟩
            | some g =>
            cases hen : g.enter κ.2.2.2.2 with
            | error _ => exact ⟨[], fun _ ⟨_, _, _, _, _, _, _, h, h', _⟩ => by simp_all⟩
            | ok p =>
            obtain ⟨L₁, hL₁⟩ := (ExceptStepFinite.callBody hooks (Func.traceOps_finite hooks hfin M 1)
              (g := g) (args := κ.2.2.2.2) (body := p.1)) κ.2.2.1
              (fun i => ans ((Step.actsOf κ.2.1).length + i))
            refine ⟨L₁.filterMap fun q => match q.1 with
              | .ret (vs, _) => some (⟨f, (o.results.map (·.1)).zip vs ++ env, os, q.2.2⟩, κ.2.1 ++ q.2.1)
              | .fuelExhausted => none, fun p' ⟨g', body, genv, vs, k, t, s₂, hg', hen', hx, hag, hp⟩ => ?_⟩
            cases hg'
            rw [hen] at hen'
            cases hen'
            exact hp ▸ List.mem_filterMap.2 ⟨_, hL₁ _ _ _ hx hag, rfl⟩
        refine ⟨C, fun δ sym ts cargs t₀ s₁ g body genv vs k t s₂ hc hg hen hx hag => ?_⟩
        obtain ⟨h₀, h₁⟩ := Act.agrees_actsOf_append hag
        exact hC _ (hLk _ _ _ _ _ _ hc h₀) _ ⟨g, body, genv, vs, k, t, s₂, hg, hen, hx, h₁, rfl⟩
      obtain ⟨Lt, hLt⟩ := Func.TTailsAt.finite (M := M) (f := f) hfin o args s ans
      have Lt : ∃ L : List (TCfg d Mem unit × List (Step (Act E Ans))),
          ∀ δ sym ts (cargs : HVector toType ts) t₀ s₁ (g : Func d) body genv t₁ s₂ env₁,
            Func.TTailsAt M f o args s δ sym ts cargs 0 t₀ s₁ → M.func? sym = some g →
            g.enter cargs.toDVals = .ok (body, genv) →
            Func.TTailEnters (Step (Act E Ans)) g cargs.toDVals s₁ t₁ s₂ env₁ →
            Act.Agrees ans (Step.actsOf (t₀ ++ t₁)) →
            ((⟨g, env₁, body, s₂⟩ : TCfg d Mem unit), t₀ ++ t₁) ∈ L := by
        obtain ⟨C, hC⟩ := TCfg.entries_finite (M := M) _ (Func.TTailEnters.finite hooks) Lt ans
        refine ⟨C, fun δ sym ts cargs t₀ s₁ g body genv t₁ s₂ env₁ hc hg hen hE hag => ?_⟩
        obtain ⟨h₀, h₁⟩ := Act.agrees_actsOf_append hag
        exact hC _ (hLt _ _ _ _ _ _ hc h₀) _ _ _ _ _ _ hg hen hE h₁
      obtain ⟨Ld, hLd⟩ := Ld
      obtain ⟨Le, hLe⟩ := Le
      obtain ⟨Lx, hLx⟩ := Lx
      obtain ⟨Lc, hLc⟩ := Lc
      obtain ⟨Lr, hLr⟩ := Lr
      obtain ⟨Lt, hLt⟩ := Lt
      refine ⟨Lt ++ Lx ++ (Ld ++ Le ++ Lc ++ Lr), fun c₁ t F h hF hag => ?_⟩
      cases h with
      | denote _ hargs' hT hc hx =>
        rw [hargs] at hargs'
        cases hargs'
        simp only [List.mem_append]
        exact .inr (.inl (.inl (.inl (hLd hT hc _ _ _ hx hag))))
      | ext _ hargs' _ hc _ _ hx =>
        rw [hargs] at hargs'
        cases hargs'
        simp only [List.mem_append]
        exact .inl (.inr (hLx _ _ _ _ _ _ _ _ _ hc hx hag))
      | tail _ hargs' _ _ hc hg _ hen hE =>
        rw [hargs] at hargs'
        cases hargs'
        simp only [List.mem_append]
        exact .inl (.inl (hLt _ _ _ _ _ _ _ _ _ _ _ _ hc hg hen hE hag))
      | goto _ hargs' hT _ hx hj hc =>
        rw [hargs] at hargs'
        cases hargs'
        simp only [List.mem_append]
        exact .inr (.inl (.inl (.inr (hLe hT hc _ _ _ _ _ hx hj hag))))
      | enter _ hargs' _ hc hg hen hE =>
        rw [hargs] at hargs'
        cases hargs'
        simp only [List.mem_append]
        exact .inr (.inl (.inr (hLc _ _ _ _ _ _ _ _ _ _ _ _ hc hg hen hE hag)))
      | @ret _ _ _ _ _ _ _ _ δ _ _ _ _ _ _ _ U _ _ _ _ hargs' _ hc hg hen hx =>
        rw [hargs] at hargs'
        cases hargs'
        cases U with
        | zero =>
          exact absurd hx Func.traceCall_zero_ne_ret
        | succ U =>
          obtain rfl : U = 0 := by omega
          simp only [List.mem_append]
          exact .inr (.inr (hLr _ _ _ _ _ _ _ _ _ _ _ _ _ hc hg hen hx hag))

omit [DecidableEq Mem] in
/-- When every rule that picks a callee has finitely many outcomes, given
the world's answers, a configuration's first op calls finitely many
functions of the module, after finitely many steps and acts that agree with
an answer stream, from finitely many traced states. -/
theorem TCfg.calls_finite (hfin : OpsStepFinite d E Ans (TraceState Mem unit))
    (c : TCfg d Mem unit) (ans : Nat → Option Ans) :
    ∃ L : List (Nat × List (Step (Act E Ans)) × TraceState Mem unit × Func d ×
        List (DVal d) × List (Operation d) × Env d),
      ∀ δ t₀ s₁ g vs body genv, c.Calls M δ t₀ s₁ g vs body genv → Act.Agrees ans (Step.actsOf t₀) →
        (δ, t₀, s₁, g, vs, body, genv) ∈ L := by
  classical
  rcases c with ⟨f, env, os, s⟩
  cases os with
  | nil => exact ⟨[], fun _ _ _ _ _ _ _ ⟨_, _, h, _⟩ => by cases h⟩
  | cons o os =>
    cases hargs : env.operands (sig o.op) o.operands with
    | error _ =>
      refine ⟨[], fun _ _ _ _ _ _ _ ⟨o', os', hos, _, _, _, _, _, _, hargs', _⟩ => ?_⟩
      dsimp only at hos hargs'
      cases hos
      simp_all
    | ok args =>
      obtain ⟨Lk, hLk⟩ := Func.TCallsAt.finite (M := M) hfin o args s ans
      refine ⟨Lk.filterMap fun κ => match M.func? κ.2.2.2.1 with
          | some g => match g.enter κ.2.2.2.2 with
            | .ok (body, genv) => some (κ.1, κ.2.1, κ.2.2.1, g, κ.2.2.2.2, body, genv)
            | .error _ => none
          | none => none,
        fun δ t₀ s₁ g vs body genv ⟨o', os', hos, _, _, args', sym, ts, cargs, hargs', hc, hg, hvs, hen⟩ hag => ?_⟩
      subst hvs
      dsimp only at hos hargs' hc
      cases hos
      rw [hargs] at hargs'
      cases hargs'
      exact List.mem_filterMap.2 ⟨_, hLk _ _ _ _ _ _ hc hag, by simp [hg, hen]⟩
end Koan
