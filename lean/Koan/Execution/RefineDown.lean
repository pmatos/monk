import Koan.Execution.RefineBudget

/-!
# Divergence of the target, allowed

A target that diverges runs out of fuel at every budget, and the source
must then diverge too, or hit UB at some budget. The previous section
cannot show it: a path that runs out of fuel holds no value to follow,
and a black box's target may spend its steps in a callee that the source
runs in one. So this section relates budgets. Let _B_ be the black box's
bound plus one, and let the target's budget be at least _B_ times one
more than the source's. Then a path of the target's run of ops that runs
out of fuel or returns is allowed by the source at its budget: the source
runs out of fuel there, or hits UB at some budget, or, on a return,
returns there values that the target's refine, while the target leaves
at least _B_ times the steps that the source leaves, plus _B_.

The proof is by strong induction on the target's budget. Each op takes
one step in both runs, a call of the same function included, whose callee
the induction covers. A black-box call is where the budgets part:

* If its target diverges on the call's arguments, the black box gives
  that its source diverges on the source's, or hits UB. So the source's
  callee runs out of fuel at any budget, or hits UB at some budget.
* Otherwise its target never runs out of fuel at any budget of at least
  the bound, so a run of it that returns takes at most the bound's steps:
  with the call's own step, at most _B_ steps of the target for the
  source's one or more. The source's callee runs out of fuel at its
  budget, or, by fuel monotonicity, returns at it what the black box
  allows.

So a path of the target with _B_ steps for each of the source's reaches a
point where the source runs out of fuel or hits UB, or keeps that ratio
to its end.
-/

namespace Koan

open SetM

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d SetM] [TyRefinement d.Ty]

/-- Every path of the target's run of ops that runs out of fuel or
returns, at a budget of at least `(bound + 1) * (N + 1)`, is allowed by
the source's run at `N`, from environments of which the target's refines
the source's, when every call names the same function in both modules or
a black box, and every terminator and every op with no callee is
monotone, among the ops of the source module's functions, of the
function `f` that runs, and of the ops `os` it runs. The hooks are
monotone; until a tail call runs them (#53), they are the defaults, unless
no call is a black box. -/
theorem Func.runOps_allowedBelow {M M' : Module d} (hmono : ∀ g ∈ M.funcs, g.OpsMonotone)
    (hk : HooksMonotone d) (hd : HooksDefault d SetM ∨ ∀ s, M.func? s = M'.func? s) {bound : Nat}
    (hcalls : CallsRefined M M' bound) (n : Nat) :
    ∀ (f : Func d) (env env' : Env d) (os : List (Operation d)) (N : Nat), f.OpsMonotone →
      MonotoneOps os → env.IsRefinedBy env' → (bound + 1) * (N + 1) ≤ n →
      ∀ e', (Func.runOps (m := SetM) M' n f env' os).run e' →
        AllowedBelow (bound + 1) (fun N => Func.runOps (m := SetM) M N f env os) N e' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env env' os N hf hops henv hN e' he'
    by_cases hgood : Ev.NotStuck e' ∧ ∀ r, e' ≠ .ub r
    case neg => exact AllowedBelow.of_not hgood
    obtain ⟨hne, hnub⟩ := hgood
    have hpos : 0 < (bound + 1) * (N + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hub : ∀ {N : Nat} {r : String} {o : Operation d} {os : List (Operation d)},
        Func.StepPath M N f env o os (.ub r) →
        (Func.runOps (m := SetM) M (N + 1) f env (o :: os)).run (.ub r) :=
      fun {_ r _ _} h => (Func.stepPath_iff (e := .ub r) (fun _ h => nomatch h)).2 h
    match n, os, N, hops, he' with
    | 0, _, _, _, _ => omega
    | _ + 1, _, 0, _, _ => exact AllowedBelow.of_exhausted (Func.run_runOps_zero.2 rfl) _
    | n + 1, [], _ + 1, _, he' => exact absurd he' (Func.run_runOps_nil hne)
    | n + 1, o :: os, N₀ + 1, hops, he' =>
      have hb : bound + (bound + 1) * (N₀ + 1) ≤ n := by rw [Nat.mul_succ] at hN; omega
      have hb' : (bound + 1) * (N₀ + 1) ≤ n := by omega
      have ihn := ih n (Nat.lt_succ_self n)
      have hmo := hops o List.mem_cons_self
      have hops' : MonotoneOps os := fun o' h => hops o' (List.mem_cons_of_mem _ h)
      have step : ∀ {c : Nat → ExceptT Stuck SetM (Result (List (DVal d) × Nat))},
          (∀ N x, Ev.NotStuck x → (c N).run x → Func.StepPath M N f env o os x) →
          AllowedBelow (bound + 1) c N₀ e' →
          AllowedBelow (bound + 1) (fun N => Func.runOps (m := SetM) M N f env (o :: os))
            (N₀ + 1) e' :=
        fun hcp => AllowedBelow.of_step (fun x hx h => (Func.stepPath_iff hx).2 (hcp _ x hx h))
          (fun ⟨N, r, h⟩ => ⟨N + 1, r, hub (hcp N _ (fun _ h => nomatch h) h)⟩)
      cases (Func.stepPath_iff hne).1 he' with
      | exitUB _ _ _ _ _ _ => exact absurd rfl (hnub _)
      | denoteUB _ _ _ _ _ => exact absurd rfl (hnub _)
      | callUB _ _ _ _ _ _ _ => exact absurd rfl (hnub _)
      | extUB _ _ _ _ _ _ => exact absurd rfl (hnub _)
      | pickUB _ _ _ _ _ => exact absurd rfl (hnub _)
      | pickExh _ _ _ _ _ hn =>
        have : 0 < (bound + 1) * (N₀ + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      | ret hreg hargs' hT hos hx hs hc =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨e₀, he₀, hle⟩ := (hmo.1 (.inl hT) args _ hr).2 hT _ hx
        match e₀, he₀, hle with
        | .ub r, he₀, _ =>
          exact AllowedBelow.of_someUB ⟨1, r, hub (.exitUB hreg hargs hT hos he₀ hc)⟩ _
        | .ok .ret, he₀, _ =>
          exact .inr (.inr ⟨_, N₀, (Func.stepPath_iff (e := .ok (.ok (.ret (args.toDVals, N₀))))
            (fun _ h => nomatch h)).2 (.ret hreg hargs hT hos he₀ hs hc),
            HVector.toDVals_isRefinedBy hr, hb'⟩)
      | goto hreg hargs' hT hos hx hj he hc =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨e₀, he₀, hle⟩ := (hmo.1 (.inl hT) args _ hr).2 hT _ hx
        match e₀, he₀, hle with
        | .ub r, he₀, _ =>
          exact AllowedBelow.of_someUB ⟨1, r, hub (.exitUB hreg hargs hT hos he₀ hc)⟩ _
        | .ok (.goto _), he₀, rfl =>
          obtain ⟨env₁, hj₁, henv₁⟩ := henv.jump hj
          exact step (fun N x _ h => .goto hreg hargs hT hos he₀ hj₁ h hc)
            (ihn _ _ _ _ _ hf (hf.jump hj) henv₁ hb' _ he)
      | tailPickUB _ _ _ _ _ _ => exact absurd rfl (hnub _)
      | tailPickExh _ _ _ _ _ _ hn =>
        have : 0 < (bound + 1) * (N₀ + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      | @tail _ _ _ _ n' _ _ _ _ hreg hargs' hT hos ht hg' hgr' hen' hx =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨cargs, ht₀, hcr⟩ | ⟨hpc, r, hpu⟩ := ht.source hr hcalls.tailCallable hmo.2
        case inr =>
          exact AllowedBelow.of_someUB
            ⟨_, r, hub (.tailPickUB (n := 0) hreg hargs hT hos hpc hpu)⟩ _
        rcases Nat.lt_or_ge N₀ (n - n') with hlt | hle
        · obtain ⟨hpc, hs⟩ := ht₀.picked_of_lt (by omega)
          have := ht.le
          exact AllowedBelow.of_exhausted ((Func.stepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.tailPickExh hreg hargs hT hos hpc hs (by omega))) _
        have hts := ht₀.at (N₀ - (n - n'))
        rw [Nat.sub_add_cancel hle] at hts
        have hbc := callee_budget ht.le hle hb
        obtain ⟨g, p, hg, hen, hm⟩ := hcalls.tailCallee_allowedBelow hmono hd hg' hcr (p' := (_, _))
          hen' hbc (fun hgm hbm env env' h e' he' =>
            ih _ (Nat.lt_succ_of_le ht.le.1) _ env env' _ _ hgm hbm h (by omega) e' he') hx hne hnub
        have hgr := (hcalls.results hg hg').symm.trans hgr'
        exact AllowedBelow.of_step
          (fun x hx h => (Func.stepPath_iff hx).2 (.tail hreg hargs hT hos hts hg hgr hen h))
          (fun ⟨N, r, h⟩ => ⟨_, r, hub (.tail hreg hargs hT hos (ht₀.at N) hg hgr hen h)⟩) hm
      | denote hreg hargs' hT hc hx hlen' he =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨e₀, he₀, hle⟩ := (hmo.1 (.inr hc) args _ hr).1 hT _ hx
        match e₀, he₀, hle with
        | .ub r, he₀, _ =>
          exact AllowedBelow.of_someUB ⟨1, r, hub (.denoteUB hreg hargs hT hc he₀)⟩ _
        | .ok rs, he₀, hrs =>
          have hvs := HVector.toDVals_isRefinedBy hrs
          have hlen := hlen'.trans (DVals.length_eq_of_isRefinedBy hvs).symm
          exact step (fun N x _ h => .denote hreg hargs hT hc he₀ hlen h)
            (ihn _ _ _ _ _ hf hops' (henv.zip_append _ hvs) hb' _ he)
      | @callExh _ _ _ _ n' _ _ _ hreg hargs' hT hc hg' hen' hx =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨cargs, hc₀, hcr⟩ | ⟨hpc, r, hpu⟩ := hc.source hr hcalls.2.2 hmo.2
        case inr =>
          exact AllowedBelow.of_someUB ⟨_, r, hub (.pickUB (n := 0) hreg hargs hT hpc hpu)⟩ _
        rcases Nat.lt_or_ge N₀ (n - n') with hlt | hle
        · obtain ⟨hpc, hs⟩ := hc₀.picked_of_lt (by omega)
          have := hc.le
          exact AllowedBelow.of_exhausted ((Func.stepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.pickExh hreg hargs hT hpc hs (by omega))) _
        have hcs := hc₀.at (N₀ - (n - n'))
        rw [Nat.sub_add_cancel hle] at hcs
        have hbc := callee_budget hc.le hle hb
        obtain ⟨g, p, hg, hen, hm⟩ := hcalls.callee_allowedBelow hmono hk hg' hcr (p' := (_, _)) hen'
          hbc (fun hgm hbm env env' h e' he' =>
            ih _ (Nat.lt_succ_of_le hc.le.1) _ env env' _ _ hgm hbm h (by omega) e' he') hx
          (fun _ h => nomatch h)
          (fun _ h => nomatch h)
        rcases hm with h | ⟨N, r, h⟩
        · exact AllowedBelow.of_exhausted ((Func.stepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.callExh hreg hargs hT hcs hg hen h)) _
        · exact AllowedBelow.of_someUB ⟨_, r, hub (.callUB hreg hargs hT (hc₀.at N) hg hen h)⟩ _
      | @callRet _ _ _ _ n' _ _ _ vs' k' _ hreg hargs' hT hc hg' hen' hx hty' hlen' he =>
        obtain ⟨args, hargs, hr⟩ := henv.operands hargs'
        obtain ⟨cargs, hc₀, hcr⟩ | ⟨hpc, r, hpu⟩ := hc.source hr hcalls.2.2 hmo.2
        case inr =>
          exact AllowedBelow.of_someUB ⟨_, r, hub (.pickUB (n := 0) hreg hargs hT hpc hpu)⟩ _
        rcases Nat.lt_or_ge N₀ (n - n') with hlt | hle
        · obtain ⟨hpc, hs⟩ := hc₀.picked_of_lt (by omega)
          have := hc.le
          exact AllowedBelow.of_exhausted ((Func.stepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.pickExh hreg hargs hT hpc hs (by omega))) _
        have hcs := hc₀.at (N₀ - (n - n'))
        rw [Nat.sub_add_cancel hle] at hcs
        have hbc := callee_budget hc.le hle hb
        obtain ⟨g, p, hg, hen, hm⟩ := hcalls.callee_allowedBelow hmono hk hg' hcr (p' := (_, _)) hen'
          hbc (fun hgm hbm env env' h e' he' =>
            ih _ (Nat.lt_succ_of_le hc.le.1) _ env env' _ _ hgm hbm h (by omega) e' he') hx
          (fun _ h => nomatch h)
          (fun _ h => nomatch h)
        rcases hm with h | ⟨N, r, h⟩ | ⟨vs, k, hx₁, hvs, hk⟩
        · exact AllowedBelow.of_exhausted ((Func.stepPath_iff (e := .ok (.ok .fuelExhausted))
            (fun _ h => nomatch h)).2 (.callExh hreg hargs hT hcs hg hen h)) _
        · exact AllowedBelow.of_someUB ⟨_, r, hub (.callUB hreg hargs hT (hc₀.at N) hg hen h)⟩ _
        have hty := (DVals.types_eq_of_isRefinedBy hvs).trans hty'
        have hlen := hlen'.trans (DVals.length_eq_of_isRefinedBy hvs).symm
        have hk'n := LeavesAtMost.callBody (fun g env os => Func.runOps_left_le M' _ g env os) _ _ hx
        have hkN := LeavesAtMost.callBody (fun g env os => Func.runOps_left_le M _ g env os) _ _ hx₁
        rw [Nat.min_eq_left hk'n] at he
        have hm := ih k' (Nat.lt_succ_of_le (Nat.le_trans hk'n hc.le.1)) _ _ _ _ k hf hops'
          (henv.zip_append _ hvs) hk _ he
        refine AllowedBelow.of_step (fun x hx h => (Func.stepPath_iff hx).2
          (.callRet hreg hargs hT hcs hg hen hx₁ hty hlen (by rwa [Nat.min_eq_left hkN]))) ?_ hm
        rintro ⟨N₂, r, h⟩
        exact ⟨_, r, Func.call_cont hreg hargs hT hc₀ hg hen hx₁ hty hlen
          (x := .ub r) (fun _ h => nomatch h) (fun h => nomatch h) h⟩

end Koan
