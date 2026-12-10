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
    (he' : (Func.callOps (m := SetM) M' n g' args'.toDVals p'.1).run e')
    (hne : Ev.NotStuck e') (hub : ∀ r, e' ≠ .ub r) :
    ∃ p, g.enter args.toDVals = .ok p ∧
      AllowedBelow (bound + 1) (fun N => Func.callOps (m := SetM) M N g args.toDVals p.1) N₀ e' := by
  have hsig := bb.sig hen'
  have hen'' : g'.enter ((args'.cast hsig).cast bb.params.symm).toDVals = .ok p' := by
    rw [HVector.toDVals_cast, HVector.toDVals_cast]; exact hen'
  have hruns : ∀ {m : Nat} {x}, (Func.callOps (m := SetM) M' m g' args'.toDVals p'.1).run x →
      (g'.runs M' ((args'.cast hsig).cast bb.params.symm) m) x.dropLeft := fun h =>
    Func.runs_of_runOps hen'' (by rw [HVector.toDVals_cast, HVector.toDVals_cast]; exact h)
  have href := bb.refines _ _ (HVector.forall₂_cast hsig hr)
  have hcast : (args.cast hsig).toDVals = args.toDVals := HVector.toDVals_cast _ _
  have ofUB : ∀ {N : Nat} {r : String}, (g.runs M (args.cast hsig) N).outcomes (.ub r) →
      ∃ p, g.enter args.toDVals = .ok p ∧
        AllowedBelow (bound + 1) (fun N => Func.callOps (m := SetM) M N g args.toDVals p.1) N₀ e' := by
    intro N r h
    obtain ⟨p, hp, hx⟩ := Func.runs_ub_inv h
    rw [hcast] at hp hx
    exact ⟨p, hp, AllowedBelow.of_someUB ⟨N, r, hx⟩ _⟩
  have ofExh : (g.runs M (args.cast hsig) N₀).outcomes .fuelExhausted →
      ∃ p, g.enter args.toDVals = .ok p ∧
        AllowedBelow (bound + 1) (fun N => Func.callOps (m := SetM) M N g args.toDVals p.1) N₀ e' := by
    intro h
    obtain ⟨p, hp, hx⟩ := Func.runs_exh_inv h
    rw [hcast] at hp hx
    exact ⟨p, hp, AllowedBelow.of_exhausted hx _⟩
  rcases bb.bounded ((args'.cast hsig).cast bb.params.symm) with hdiv | hbdd
  · obtain ⟨s₀, hs₀, hle⟩ := href .fuelExhausted hdiv
    match s₀, hs₀, hle with
    | .ub r, ⟨N, hN⟩, _ => exact ofUB hN
    | .fuelExhausted, hs₀, _ => exact ofExh (hs₀ N₀)
    | .ret _, _, hle => exact hle.elim
  have hbn : bound ≤ n := by omega
  match e', he', hne, hub with
  | .ok (.ok .fuelExhausted), he', _, _ =>
    exact absurd (hruns he') (hbdd n hbn)
  | .ok (.ok (.ret (vs', k'))), he', _, _ =>
    have hk' : n - bound ≤ k' := by
      have ha := Ahead.callBody (g := g') (args := args'.toDVals) (body := p'.1)
        (fun g env os => Func.runOps_ahead M' bound (n - bound) g env os)
        fun g env os => Func.runOps_left_le M' bound g env os
      rw [Nat.add_sub_cancel' hbn] at ha
      rcases ha.down_ret _ _ he' with ⟨h, _⟩ | h
      · exact h
      · exact absurd (hruns h) (hbdd bound (Nat.le_refl _))
    obtain ⟨s₀, hs₀, hle⟩ := href (.ret vs') ⟨n, hruns he'⟩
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
      rw [hcast] at hp hx
      have hk := LeavesAtMost.callBody (fun g env os => Func.runOps_left_le M N₀ g env os) vs k hx
      have hmul : (bound + 1) * (k + 1) ≤ (bound + 1) * (N₀ + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)
      exact ⟨p, hp, .inr (.inr ⟨vs, k, hx, hvs, by omega⟩)⟩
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

/-- A call of `g` on arguments that refine others is allowed below by the
call on those others, when the hooks are monotone and the callee's body, on
an environment that refines another, is allowed below by its body on the
other. -/
theorem AllowedBelow.callOps (hm : HooksMonotone d) {B N₀ : Nat} {M M' : Module d} {n : Nat}
    {g : Func d} {body : List (Operation d)} {args args' : List (DVal d)} (hr : args ⊑ args')
    (ih : ∀ env env' : Env d, env.IsRefinedBy env' → ∀ e',
      (Func.runOps (m := SetM) M' n g env' body).run e' →
        AllowedBelow B (fun N => Func.runOps (m := SetM) M N g env body) N₀ e')
    {e' : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.callOps (m := SetM) M' n g args' body).run e') :
    AllowedBelow B (fun N => Func.callOps (m := SetM) M N g args body) N₀ e' := by
  have hsrc : ∀ N e, (Func.callOps (m := SetM) M N g args body).run e ↔ _ := fun N e => by
    simp only [Func.callOps, Func.callBody_setM]
    exact Iff.rfl
  simp only [Func.callOps, Func.callBody_setM] at he'
  rcases run_lift_bind.1 he' with ⟨slots, hs, he'⟩ | ⟨r, _, rfl⟩
  · rcases run_lift_bind.1 he' with ⟨a', ha', he'⟩ | ⟨r, _, rfl⟩
    · obtain ⟨e₀, he₀, hle⟩ := hm.enterArgs _ hr _ ha'
      match e₀, he₀, hle with
      | .ub r, he₀, _ =>
        exact AllowedBelow.of_someUB ⟨0, r, (hsrc _ _).2
          (run_lift_bind.2 (.inl ⟨slots, hs, run_lift_bind.2 (.inr ⟨r, he₀, rfl⟩)⟩))⟩ _
      | .ok a, he₀, ha =>
        have hall := ih _ _ (Env.isRefinedBy_bindParams g ha)
        have srcGo : ∀ N x e₂,
            (Func.runOps (m := SetM) M N g (g.bindParams a) body).run (.ok (.ok x)) →
            ((match x with
              | .fuelExhausted => pure .fuelExhausted
              | .ret (vs, k) => do
                let ws ← ExceptT.lift (leaveResults (m := SetM) g.resultAttrsAll slots vs)
                pure (Result.ret (ws, k))) :
              ExceptT Stuck SetM (Result (List (DVal d) × Nat))).run e₂ →
            (Func.callOps (m := SetM) M N g args body).run e₂ := fun N x e₂ hN h₂ =>
          (hsrc _ _).2 (run_lift_bind.2 (.inl ⟨slots, hs, run_lift_bind.2 (.inl ⟨a, he₀,
            (run_bind _ _ _).2 (.inl ⟨_, hN, h₂⟩)⟩)⟩))
        have hUB : SomeUB (fun N => Func.runOps (m := SetM) M N g (g.bindParams a) body) →
            SomeUB (fun N => Func.callOps (m := SetM) M N g args body) := fun ⟨N, r, hN⟩ =>
          ⟨N, r, (hsrc _ _).2 (run_lift_bind.2 (.inl ⟨slots, hs, run_lift_bind.2 (.inl ⟨a, he₀,
            (run_bind _ _ _).2 (.inr (.inr ⟨r, hN, rfl⟩))⟩)⟩))⟩
        rcases (run_bind _ _ _).1 he' with ⟨x, hx, hk⟩ | ⟨st, _, rfl⟩ | ⟨r, _, rfl⟩
        · match x, hx, hk with
          | .fuelExhausted, hx, hk =>
            cases (run_pure _ _).1 hk
            rcases hall _ hx with h | h
            · exact .inl (srcGo _ _ _ h rfl)
            · exact .inr (hUB h)
          | .ret (vs', k'), hx, hk =>
            rcases run_lift_bind.1 hk with ⟨ws', hws', hk⟩ | ⟨r, _, rfl⟩
            · cases (run_pure _ _).1 hk
              rcases hall _ hx with h | h | ⟨vs, k, hN, hvs, hk⟩
              · exact .inl (srcGo _ _ _ h rfl)
              · exact .inr (.inl (hUB h))
              · obtain ⟨e₁, he₁, hle₁⟩ := hm.leaveResults _ slots hvs _ hws'
                match e₁, he₁, hle₁ with
                | .ub r, he₁, _ =>
                  exact .inr (.inl ⟨N₀, r, srcGo _ _ _ hN (run_lift_bind.2 (.inr ⟨r, he₁, rfl⟩))⟩)
                | .ok ws, he₁, hws =>
                  exact .inr (.inr ⟨ws, k, srcGo _ _ _ hN (run_lift_bind.2 (.inl ⟨ws, he₁, rfl⟩)),
                    hws, hk⟩)
            · trivial
        · trivial
        · trivial
    · trivial
  · trivial

/-- A tail call of `g` on arguments that refine others allows below what
the tail call on those others does, as `AllowedBelow.callOps` says of a
call: a tail call runs only the places of its arguments (#53's stage 3b). -/
theorem AllowedBelow.tailOps (hm : HooksMonotone d) {B N₀ : Nat} {M M' : Module d} {n : Nat}
    {g : Func d} {body : List (Operation d)} {args args' : List (DVal d)} (hr : args ⊑ args')
    (ih : ∀ env env' : Env d, env.IsRefinedBy env' → ∀ e',
      (Func.runOps (m := SetM) M' n g env' body).run e' →
        AllowedBelow B (fun N => Func.runOps (m := SetM) M N g env body) N₀ e')
    {e' : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.tailOps (m := SetM) M' n g args' body).run e') :
    AllowedBelow B (fun N => Func.tailOps (m := SetM) M N g args body) N₀ e' := by
  have hsrc : ∀ N e, (Func.tailOps (m := SetM) M N g args body).run e ↔ _ := fun N e => by
    simp only [Func.tailOps, Func.tailBody_setM]
    exact Iff.rfl
  simp only [Func.tailOps, Func.tailBody_setM] at he'
  rcases run_lift_bind.1 he' with ⟨a', ha', he'⟩ | ⟨r, _, rfl⟩
  · obtain ⟨e₀, he₀, hle⟩ := hm.enterArgs _ hr _ ha'
    match e₀, he₀, hle with
    | .ub r, he₀, _ =>
      exact AllowedBelow.of_someUB ⟨0, r, (hsrc _ _).2 (run_lift_bind.2 (.inr ⟨r, he₀, rfl⟩))⟩ _
    | .ok a, he₀, ha =>
      have go : ∀ N x, (Func.runOps (m := SetM) M N g (g.bindParams a) body).run x →
          (Func.tailOps (m := SetM) M N g args body).run x := fun N x hN =>
        (hsrc _ _).2 (run_lift_bind.2 (.inl ⟨a, he₀, hN⟩))
      exact AllowedBelow.of_step (fun x _ hx => go _ x hx) (fun ⟨N, r, hN⟩ => ⟨N, r, go _ _ hN⟩)
        (ih _ _ (Env.isRefinedBy_bindParams g ha) _ he')
  · trivial

/-- A path of a call's callee in the target that runs out of fuel or
returns is allowed at `N₀` by the source's callee: the same function, by
the induction `ih`, or a black box. The induction is asked only of a
function of the source module, whose ops are monotone, from the ops of
its entry block. -/
theorem CallsRefined.callee_allowedBelow {M M' : Module d} {bound : Nat}
    (hc : CallsRefined M M' bound) (hmono : ∀ g ∈ M.funcs, g.OpsMonotone) (hk : HooksMonotone d)
    {s : Name} {g₀ : Func d} (hg' : M'.func? s = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {p' : List (Operation d) × Env d} (hen' : g₀.enter args'.toDVals = .ok p') {n N₀ : Nat}
    (hn : bound + (bound + 1) * (N₀ + 1) ≤ n)
    (ih : g₀.OpsMonotone → MonotoneOps p'.1 → ∀ (env env' : Env d), env.IsRefinedBy env' →
      ∀ e', (Func.runOps (m := SetM) M' n g₀ env' p'.1).run e' →
        AllowedBelow (bound + 1) (fun N => Func.runOps (m := SetM) M N g₀ env p'.1) N₀ e')
    {e' : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.callOps (m := SetM) M' n g₀ args'.toDVals p'.1).run e')
    (hne : Ev.NotStuck e') (hub : ∀ r, e' ≠ .ub r) :
    ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      AllowedBelow (bound + 1) (fun N => Func.callOps (m := SetM) M N g args.toDVals p.1) N₀ e' := by
  rcases hc.1 s with hsame | ⟨g, g', hg, hg'', bb⟩
  · obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hg : M.func? s = some g₀ := hsame ▸ hg'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact ⟨g₀, (p'.1, genv), hg, hen,
      AllowedBelow.callOps hk (HVector.toDVals_isRefinedBy hr) (ih hf (hf.enter hen')) he'⟩
  · rw [hg''] at hg'
    cases hg'
    obtain ⟨p, hen, hm⟩ := bb.allowedBelow hr hn hen' he' hne hub
    exact ⟨g, p, hg, hen, hm⟩

/-- A path of a tail call's callee in the target that runs out of fuel or
returns is allowed at `N₀` by the source's callee, as
`CallsRefined.callee_allowedBelow` says of a call. A tail call runs only
the places of its arguments, while a black box speaks of whole calls: so
the hooks are the defaults here, unless no call is a black box (#260, #293). -/
theorem CallsRefined.tailCallee_allowedBelow {M M' : Module d} {bound : Nat}
    (hc : CallsRefined M M' bound) (hmono : ∀ g ∈ M.funcs, g.OpsMonotone) (hk : HooksMonotone d)
    (hd : HooksDefault d SetM ∨ ∀ s, M.func? s = M'.func? s) {s : Name} {g₀ : Func d}
    (hg' : M'.func? s = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {p' : List (Operation d) × Env d} (hen' : g₀.enter args'.toDVals = .ok p') {n N₀ : Nat}
    (hn : bound + (bound + 1) * (N₀ + 1) ≤ n)
    (ih : g₀.OpsMonotone → MonotoneOps p'.1 → ∀ (env env' : Env d), env.IsRefinedBy env' →
      ∀ e', (Func.runOps (m := SetM) M' n g₀ env' p'.1).run e' →
        AllowedBelow (bound + 1) (fun N => Func.runOps (m := SetM) M N g₀ env p'.1) N₀ e')
    {e' : Ev (Except Stuck (Result (List (DVal d) × Nat)))}
    (he' : (Func.tailOps (m := SetM) M' n g₀ args'.toDVals p'.1).run e')
    (hne : Ev.NotStuck e') (hub : ∀ r, e' ≠ .ub r) :
    ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      AllowedBelow (bound + 1) (fun N => Func.tailOps (m := SetM) M N g args.toDVals p.1) N₀ e' := by
  have same : M.func? s = some g₀ → ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      AllowedBelow (bound + 1) (fun N => Func.tailOps (m := SetM) M N g args.toDVals p.1) N₀ e' :=
    fun hg => by
    obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact ⟨g₀, (p'.1, genv), hg, hen,
      AllowedBelow.tailOps hk (HVector.toDVals_isRefinedBy hr) (ih hf (hf.enter hen')) he'⟩
  rcases hc.1 s with hsame | ⟨g, g', hg, hg'', bb⟩
  · exact same (hsame ▸ hg')
  rcases hd with hd | hall
  case inr => exact same ((hall s).trans hg')
  · rw [hg''] at hg'
    cases hg'
    obtain ⟨⟨body, genv⟩, hen, hm⟩ := bb.allowedBelow hr hn hen'
      (by rw [Func.callOps, Func.callBody_setM_default hd hen']
          rw [Func.tailOps, Func.tailBody_setM_default hd hen'] at he'; exact he') hne hub
    refine ⟨g, (body, genv), hg, hen, ?_⟩
    have hsrc : (fun N => Func.callOps (m := SetM) M N g args.toDVals body) =
        fun N => Func.tailOps (m := SetM) M N g args.toDVals body :=
      funext fun _ => (Func.callBody_setM_default hd hen).trans
        (Func.tailBody_setM_default hd hen).symm
    rwa [hsrc] at hm

end Koan
