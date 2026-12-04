import Koan.Execution.RefineUp

/-!
# Budgets of a run that the source allows

The tools of the next section, on divergence of the target: the paths of
the target that the source allows at a budget (`AllowedBelow`), and a black
box's or a callee's paths so allowed. A path of a black box's target that
runs out of fuel or returns, on arguments that refine the source's, at a
budget of at least the box's bound plus one times one more than the
source's, is allowed by the source's callee at its budget: when the target
diverges, the source diverges or hits UB; otherwise the target's run takes
at most the bound's steps, and the source's, by fuel monotonicity, runs out
of fuel or returns what the black box allows.
-/

namespace Koan

open SetM

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d SetM] [TyRefinement d.Ty]

/-- The source `src` at the budget `N` allows the target's path that runs
out of fuel or returns: it runs out of fuel at `N`, or hits UB at some
budget, or, on a return, it returns at `N` values that the target's
refine, and leaves at most a `B`th of the steps that the target leaves.
A path that hits UB or is stuck asks nothing here. -/
def AllowedBelow (B : Nat) (src : Nat → ExceptT Stuck SetM (Result (List (DVal d) × Nat)))
    (N : Nat) : Ev (Except Stuck (Result (List (DVal d) × Nat))) → Prop
  | .ok (.ok .fuelExhausted) => (src N).run (.ok (.ok .fuelExhausted)) ∨ SomeUB src
  | .ok (.ok (.ret (vs', k'))) => (src N).run (.ok (.ok .fuelExhausted)) ∨ SomeUB src ∨
    ∃ vs k, (src N).run (.ok (.ok (.ret (vs, k)))) ∧ vs ⊑ vs' ∧ B * (k + 1) ≤ k'
  | _ => True

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectDenote d SetM] in
/-- UB at some budget allows every path. -/
theorem AllowedBelow.of_someUB {B N : Nat}
    {src : Nat → ExceptT Stuck SetM (Result (List (DVal d) × Nat))} (h : SomeUB src) :
    ∀ e, AllowedBelow B src N e
  | .ok (.ok .fuelExhausted) => .inr h
  | .ok (.ok (.ret _)) => .inr (.inl h)
  | .ub _ | .ok (.error _) => trivial

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectDenote d SetM] in
/-- Running out of fuel at `N` allows every path. -/
theorem AllowedBelow.of_exhausted {B N : Nat}
    {src : Nat → ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    (h : (src N).run (.ok (.ok .fuelExhausted))) : ∀ e, AllowedBelow B src N e
  | .ok (.ok .fuelExhausted) => .inl h
  | .ok (.ok (.ret _)) => .inl h
  | .ub _ | .ok (.error _) => trivial

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectDenote d SetM] in
/-- A path allowed by the rest of a run at the budget `N` is allowed by
the whole at `N'`, when every way that the rest ends at `N` is a way that
the whole ends at `N'`, and UB of the rest at some budget is UB of the
whole at some budget. -/
theorem AllowedBelow.of_step {B N N' : Nat}
    {src c : Nat → ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    {e : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (hstep : ∀ x, Ev.NotStuck x → (c N).run x → (src N').run x)
    (hub : SomeUB c → SomeUB src) : AllowedBelow B c N e → AllowedBelow B src N' e := by
  match e with
  | .ub _ | .ok (.error _) => exact fun _ => trivial
  | .ok (.ok .fuelExhausted) =>
    rintro (h | h)
    · exact .inl (hstep _ (fun _ h => nomatch h) h)
    · exact .inr (hub h)
  | .ok (.ok (.ret _)) =>
    rintro (h | h | ⟨vs, k, h, hr, hk⟩)
    · exact .inl (hstep _ (fun _ h => nomatch h) h)
    · exact .inr (.inl (hub h))
    · exact .inr (.inr ⟨vs, k, hstep (.ok (.ok (.ret (vs, k)))) (fun _ h => nomatch h) h, hr, hk⟩)

/-- A path of a black box's target that runs out of fuel or returns, called
on arguments that refine the source's at a budget `n` of at least
`bound + (bound + 1) * (N₀ + 1)`, is allowed by the source's callee at
`N₀`, which starts. -/
theorem BlackBox.allowedBelow {M M' : Module d} {bound : Nat} {g g' : Func d}
    (bb : BlackBox M M' bound g g') {ts : List d.Ty} {args args' : HVector toType ts}
    (hr : args.Forall₂ TyRefinement.IsRefinedBy args') {n N₀ : Nat}
    (hn : bound + (bound + 1) * (N₀ + 1) ≤ n) {p' : List (Operation d) × Env d}
    (hen' : g'.enter args'.toDVals = .ok p')
    {e' : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.runOps (m := SetM) M' n g' p'.2 p'.1).run e')
    (hne : Ev.NotStuck e') (hub : ∀ r, e' ≠ .ub r) :
    ∃ p, g.enter args.toDVals = .ok p ∧
      AllowedBelow (bound + 1) (fun N => Func.runOps (m := SetM) M N g p.2 p.1) N₀ e' := by
  have hsig := bb.sig hen'
  have hen'' : g'.enter ((args'.cast hsig).cast bb.params.symm).toDVals = .ok p' := by
    rw [HVector.toDVals_cast, HVector.toDVals_cast]; exact hen'
  have href := bb.refines _ _ (HVector.forall₂_cast hsig hr)
  have hcast : (args.cast hsig).toDVals = args.toDVals := HVector.toDVals_cast _ _
  have ofUB : ∀ {N : Nat} {r : String}, (g.runs M (args.cast hsig) N).outcomes (.ub r) →
      ∃ p, g.enter args.toDVals = .ok p ∧
        AllowedBelow (bound + 1) (fun N => Func.runOps (m := SetM) M N g p.2 p.1) N₀ e' := by
    intro N r h
    obtain ⟨p, hp, hx⟩ := Func.runs_ub_inv h
    exact ⟨p, hcast ▸ hp, AllowedBelow.of_someUB ⟨N, r, hx⟩ _⟩
  have ofExh : (g.runs M (args.cast hsig) N₀).outcomes .fuelExhausted →
      ∃ p, g.enter args.toDVals = .ok p ∧
        AllowedBelow (bound + 1) (fun N => Func.runOps (m := SetM) M N g p.2 p.1) N₀ e' := by
    intro h
    obtain ⟨p, hp, hx⟩ := Func.runs_exh_inv h
    exact ⟨p, hcast ▸ hp, AllowedBelow.of_exhausted hx _⟩
  rcases bb.bounded ((args'.cast hsig).cast bb.params.symm) with hdiv | hbdd
  · obtain ⟨s₀, hs₀, hle⟩ := href .fuelExhausted hdiv
    match s₀, hs₀, hle with
    | .ub r, ⟨N, hN⟩, _ => exact ofUB hN
    | .fuelExhausted, hs₀, _ => exact ofExh (hs₀ N₀)
    | .ret _, _, hle => exact hle.elim
  have hbn : bound ≤ n := by omega
  match e', he', hne, hub with
  | .ok (.ok .fuelExhausted), he', _, _ =>
    exact absurd (Func.runs_of_runOps hen'' he') (hbdd n hbn)
  | .ok (.ok (.ret (vs', k'))), he', _, _ =>
    have hk' : n - bound ≤ k' := by
      have ha := Func.runOps_ahead M' bound (n - bound) g' p'.2 p'.1
      rw [Nat.add_sub_cancel' hbn] at ha
      rcases ha.down_ret _ _ he' with ⟨h, _⟩ | h
      · exact h
      · exact absurd (Func.runs_of_runOps hen'' h) (hbdd bound (Nat.le_refl _))
    obtain ⟨s₀, hs₀, hle⟩ := href (.ret vs') ⟨n, Func.runs_of_runOps hen'' he'⟩
    match s₀, hs₀, hle with
    | .ub r, ⟨N, hN⟩, _ => exact ofUB hN
    | .fuelExhausted, _, hle => exact hle.elim
    | .ret vs, ⟨N₁, hN₁⟩, hvs =>
      by_cases hex : (g.runs M (args.cast hsig) N₀).outcomes .fuelExhausted
      · exact ofExh hex
      have hfm := Func.fuelMonotone M g (args.cast hsig)
      have hret : (g.runs M (args.cast hsig) N₀).outcomes (.ret vs) := by
        rcases Nat.le_total N₁ N₀ with h | h
        · exact hfm.up (o := .ret vs) h (fun h => nomatch h) hN₁
        · exact (hfm.down (o := .ret vs) h (fun h => nomatch h) hN₁).resolve_right hex
      obtain ⟨p, hp, k, hx⟩ := Func.runs_ret_inv hret
      have hk := Func.runOps_left_le M N₀ g p.2 p.1 vs k hx
      have hmul : (bound + 1) * (k + 1) ≤ (bound + 1) * (N₀ + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)
      exact ⟨p, hcast ▸ hp, .inr (.inr ⟨vs, k, hx, hvs, by omega⟩)⟩
  | .ub r, _, _, hub => exact absurd rfl (hub r)
  | .ok (.error st), _, hne, _ => exact absurd rfl (hne st)

omit [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectDenote d SetM] in
/-- A path that hits UB or is stuck is allowed by every source. -/
theorem AllowedBelow.of_not {B N : Nat}
    {src : Nat → ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    {e : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : ¬ (Ev.NotStuck e ∧ ∀ r, e ≠ .ub r)) : AllowedBelow B src N e := by
  match e with
  | .ub _ | .ok (.error _) => trivial
  | .ok (.ok .fuelExhausted) | .ok (.ok (.ret _)) =>
    exact (h ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩).elim

/-- A path of a call's callee in the target that runs out of fuel or
returns is allowed at `N₀` by the source's callee: the same function, by
the induction `ih`, or a black box. The induction is asked only of a
function of the source module, whose ops are monotone, from the ops of
its entry block. -/
theorem CallsRefined.callee_allowedBelow {M M' : Module d} {bound : Nat}
    (hc : CallsRefined M M' bound) (hmono : ∀ g ∈ M.funcs, g.OpsMonotone)
    {s : Name} {g₀ : Func d} (hg' : M'.func? s = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {p' : List (Operation d) × Env d} (hen' : g₀.enter args'.toDVals = .ok p') {n N₀ : Nat}
    (hn : bound + (bound + 1) * (N₀ + 1) ≤ n)
    (ih : g₀.OpsMonotone → MonotoneOps p'.1 → ∀ (env env' : Env d), env.IsRefinedBy env' →
      ∀ e', (Func.runOps (m := SetM) M' n g₀ env' p'.1).run e' →
        AllowedBelow (bound + 1) (fun N => Func.runOps (m := SetM) M N g₀ env p'.1) N₀ e')
    {e' : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.runOps (m := SetM) M' n g₀ p'.2 p'.1).run e')
    (hne : Ev.NotStuck e') (hub : ∀ r, e' ≠ .ub r) :
    ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      AllowedBelow (bound + 1) (fun N => Func.runOps (m := SetM) M N g p.2 p.1) N₀ e' := by
  rcases hc.1 s with hsame | ⟨g, g', hg, hg'', bb⟩
  · obtain ⟨genv, hen, hgenv⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hg : M.func? s = some g₀ := hsame ▸ hg'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact ⟨g₀, (p'.1, genv), hg, hen, ih hf (hf.enter hen') genv p'.2 hgenv e' he'⟩
  · rw [hg''] at hg'
    cases hg'
    obtain ⟨p, hen, hm⟩ := bb.allowedBelow hr hn hen' he' hne hub
    exact ⟨g, p, hg, hen, hm⟩

end Koan
