import Koan.Execution.MemoryFinite
import Koan.Execution.MemoryRefineDown

/-!
# A callee's budget, and a tail call's, with ops of finitely many outcomes

Two cases of `Func.memOps_notExhausted_of_finite`
(`Koan.Execution.MemoryFiniteDown`). A callee of the target, called on
arguments and from memories that refine the source's call's, has a budget
at which it does not run out of fuel, when the source's callee never hits
UB and does not run out of fuel at its budget: the same function in both,
which the induction covers, or a black box, whose target cannot diverge on
the call's arguments and memories, since its source would then diverge or
hit UB there.

A tail call (ADR-2026-11-09-1553) runs its callee in its caller's place,
from the memories with the caller's frame left and a fresh one entered: as
a call does from the memories with the caller's frame left, with the
callee's end the caller's. So a tail call of finitely many callees,
arguments and memories, each with a budget for its callee, has the largest
of them, plus the steps it takes before its callee's, as a budget at which
the target's run does not run out of fuel.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] [TyRefinement d.Ty]

/-- A callee of the target, called on arguments that refine the source's
call's, from memories that refine the source's call's, has a budget at
which it does not run out of fuel, when the source's callee never hits UB
and does not run out of fuel at `N`, and the run of the same function at
`N` has such a budget (`ih`). -/
theorem Func.memCall_notExhausted_of_finite {M M' : Module d}
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit) (hcalls : MemCallsRefined Mem unit M M')
    {N : Nat} {s : Name} {ts : List d.Ty} {cargs cargs' : HVector toType ts}
    {S₁ S₁' : Memories Mem unit} (hcr : cargs.Forall₂ TyRefinement.IsRefinedBy cargs')
    (hS₁ : S₁ ⊑ S₁') {g₀ : Func d} {p' : List (Operation d) × Env d}
    (hg' : M'.func? s = some g₀) (hen' : g₀.enter cargs'.toDVals = .ok p')
    (callUB : ∀ {g : Func d} {p : List (Operation d) × Env d} {N' : Nat} {r : String},
      M.func? s = some g → g.enter cargs.toDVals = .ok p →
      (Func.memCall M N' g p.2 p.1 S₁).run (.ub r) → False)
    (callExh : ∀ {g : Func d} {p : List (Operation d) × Env d},
      M.func? s = some g → g.enter cargs.toDVals = .ok p →
      (Func.memCall M N g p.2 p.1 S₁).run (.ok (.ok .fuelExhausted)) → False)
    (ih : ∀ (f : Func d) (env env' : Env d) (os : List (Operation d)) (S S' : Memories Mem unit),
      f.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit os → env.IsRefinedBy env' → S ⊑ S' →
      ¬ SomeUB (fun N => Func.memOps M N f env os S) →
      ¬ (Func.memOps M N f env os S).run (.ok (.ok .fuelExhausted)) →
      ∃ n, ¬ (Func.memOps M' n f env' os S').run (.ok (.ok .fuelExhausted))) :
    ∃ n₁, ¬ (Func.memCall M' n₁ g₀ p'.2 p'.1 S₁').run (.ok (.ok .fuelExhausted)) := by
  have hexh : Ev.NotStuck (.ok (.ok .fuelExhausted) :
      Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))) :=
    fun _ h => nomatch h
  by_cases hsame : M'.func? s = M.func? s
  · have hg : M.func? s = some g₀ := hsame ▸ hg'
    obtain ⟨genv, hen, hgenv⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hcr) hen'
    have hgf := hmono g₀ (List.mem_of_find?_eq_some hg)
    obtain ⟨n₁, h₁⟩ := ih g₀ genv p'.2 p'.1 S₁.enter S₁'.enter
      hgf (hgf.enter (p := (p'.1, genv)) hen) hgenv hS₁.enter
      (fun ⟨_, _, h⟩ => callUB (p := (p'.1, genv)) hg hen (Func.memCall_ub_of_memOps h))
      (fun h => callExh (p := (p'.1, genv)) hg hen (Func.memCall_exhausted_iff.2 h))
    exact ⟨n₁, fun h => h₁ (Func.memCall_exhausted_iff.1 h)⟩
  rcases hcalls.1 s with h | ⟨g, g', hg, hg'', bb⟩
  · exact absurd h hsame
  rw [hg''] at hg'
  cases hg'
  have hsig := bb.sig hen'
  have inv := fun {N x} => Func.memRunsFrom_run_cast (M := M) (args := cargs) (S := S₁)
    (N := N) (x := x) hsig
  by_cases hdiv : ∀ m, (g₀.memRunsFrom M' ((cargs'.cast hsig).cast bb.params.symm, S₁')
    m).outcomes .fuelExhausted
  case neg =>
    obtain ⟨m, hm⟩ := Classical.not_forall.1 hdiv
    exact ⟨m, fun h => hm (bb.target_run hen' hexh h)⟩
  exfalso
  obtain ⟨s₀, hs₀, hle⟩ := bb.refines _ _ S₁ S₁' (HVector.forall₂_cast hsig hcr) hS₁
    .fuelExhausted hdiv
  match s₀, hs₀, hle with
  | .ub r, ⟨N', hN'⟩, _ =>
    obtain ⟨p, hp, e, he, hx⟩ := inv (x := .ub r) (fun _ h => nomatch h) hN'
    match e, he, hx with
    | .ub _, he, rfl => exact callUB hg hp he
  | .fuelExhausted, hs₀, _ =>
    obtain ⟨p, hp, e, he, hx⟩ := inv (x := .ok (.ok .fuelExhausted))
      (fun _ h => nomatch h) (hs₀ N)
    match e, he, hx with
    | .ok (.ok .fuelExhausted), he, _ => exact callExh hg hp he
  | .ret _, _, hle => exact hle.elim

section

variable {M : Module d} {g : Func d} {genv : Env d} {body : List (Operation d)}
  {S : Memories Mem unit} {n : Nat}

omit [TyRefinement d.Ty] in
/-- A tail call's callee runs out of fuel exactly when it does as a callee
called from the memories with the caller's frame left. -/
theorem Func.memTail_exhausted_iff :
    (Func.memTail M n g genv body S).run (.ok (.ok .fuelExhausted)) ↔
      (Func.memCall M n g genv body S.exit).run (.ok (.ok .fuelExhausted)) := by
  rw [Func.memTail_eq_call]
  constructor
  · intro h
    rcases (SetM.run_map _ _ _).1 h with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · match r, hr, he with
      | .fuelExhausted, hr, _ => exact hr
      | .ret _, _, he => cases he
    · cases he
    · cases he
  · exact fun h => (SetM.run_map _ _ _).2 (.inl ⟨_, h, rfl⟩)

omit [TyRefinement d.Ty] in
/-- UB of a tail call's callee as a callee called from the memories with
the caller's frame left is UB of the tail call's callee. -/
theorem Func.memTail_ub_of_call {r : String}
    (h : (Func.memCall M n g genv body S.exit).run (.ub r)) :
    (Func.memTail M n g genv body S).run (.ub r) := by
  rw [Func.memTail_eq_call]
  exact (SetM.run_map _ _ _).2 (.inr (.inr ⟨r, h, rfl⟩))

end

/-- A path of a tail call of `f`, with `n` steps for its callee, to the
symbol `s` on the arguments `dvs`, from the memories `S₁`, that runs out of
fuel in the callee. -/
def Func.TailRunsOut (M : Module d) (n : Nat) (f : Func d) (s : Name) (dvs : List (DVal d))
    (S₁ : Memories Mem unit) : Prop :=
  ∃ g p, M.func? s = some g ∧ g.results = f.results ∧ g.enter dvs = .ok p ∧
    (Func.memTail M n g p.2 p.1 S₁).run (.ok (.ok .fuelExhausted))

omit [TyRefinement d.Ty] in
/-- A tail call that runs out of fuel with more steps for its callee runs
out of fuel with fewer. -/
theorem Func.TailRunsOut.down {M : Module d} {n j : Nat} {f : Func d} {s : Name}
    {dvs : List (DVal d)} {S₁ : Memories Mem unit} (h : Func.TailRunsOut M (n + j) f s dvs S₁) :
    Func.TailRunsOut M n f s dvs S₁ := by
  obtain ⟨g, p, hg, hgr, hen, hx⟩ := h
  refine ⟨g, p, hg, hgr, hen, ?_⟩
  rw [Func.memTail_exhausted_iff, Func.memCall_exhausted_iff] at hx ⊢
  exact Func.memOps_exhausted_down M n j _ _ _ _ hx

/-- A tail call of the ops `o :: os`, whose source run with memory never
hits UB and does not run out of fuel at `N + 1`, has a budget at which the
target's run of the same ops does not run out of fuel, from an environment
and memories that refine the source's, when its rule that picks a callee
has finitely many outcomes, and the run at each budget up to `N` of each
function has such a budget (`ih`). -/
theorem Func.memOps_notExhausted_tail {M M' : Module d}
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit) (hfin : OpsFinite d Mem unit)
    (hcalls : MemCallsRefined Mem unit M M') {N : Nat} {f : Func d} {env env' : Env d}
    {o : Operation d} {os : List (Operation d)} {S S' : Memories Mem unit}
    {args args' : HVector toType (sig o.op)} (hops : MemMonotoneOps Mem unit (o :: os))
    (hS : S ⊑ S') (hreg : o.ownsCoreRegion = false)
    (hargs : env.operands (sig o.op) o.operands = .ok args)
    (hargs' : env'.operands (sig o.op) o.operands = .ok args')
    (hr : args.Forall₂ TyRefinement.IsRefinedBy args') (hT : isTerminator o.op = true)
    (hcs : callee? o.op ≠ none)
    (hnu : ¬ SomeUB (fun N => Func.memOps M N f env (o :: os) S))
    (hnx : ¬ (Func.memOps M (N + 1) f env (o :: os) S).run (.ok (.ok .fuelExhausted)))
    (ih : ∀ N' ≤ N, ∀ (g : Func d) (env env' : Env d) (os : List (Operation d))
      (S S' : Memories Mem unit),
      g.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit os → env.IsRefinedBy env' → S ⊑ S' →
      ¬ SomeUB (fun N => Func.memOps M N g env os S) →
      ¬ (Func.memOps M N' g env os S).run (.ok (.ok .fuelExhausted)) →
      ∃ n, ¬ (Func.memOps M' n g env' os S').run (.ok (.ok .fuelExhausted))) :
    ∃ n, ¬ (Func.memOps M' n f env' (o :: os) S').run (.ok (.ok .fuelExhausted)) := by
  have hexh : Ev.NotStuck (.ok (.ok .fuelExhausted) :
      Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))) :=
    fun _ h => nomatch h
  have src : ∀ {N' x}, Ev.NotStuck x → Func.MemStepPath M N' f env o os S x →
      (Func.memOps M (N' + 1) f env (o :: os) S).run x :=
    fun hx h => (Func.memStepPath_iff hx).2 h
  have same : ∀ {a}, env'.operands (sig o.op) o.operands = .ok a → a = args' :=
    fun h => Except.ok.inj (h.symm.trans hargs')
  have hmo := hops o List.mem_cons_self
  by_cases hos : os = []
  case neg =>
    exact ⟨1, fun hx => by
        cases (Func.memStepPath_iff hexh).1 hx with
        | goto _ _ _ hos' => exact hos hos'
        | tail _ _ _ hos' => exact hos hos'
        | tailPickExh _ _ _ hos' => exact hos hos'
        | denote _ _ hT' => simp_all
        | pickExh _ _ hT' => simp_all
        | callExh _ _ hT' => simp_all
        | callRet _ _ hT' => simp_all⟩
  obtain ⟨Tt, hTt⟩ := Func.MemTailsAt.cover hfin M' f o args' S'
  obtain ⟨m, hm⟩ := List.exists_budget (L := Tt)
    (Q := fun t m => (∃ (n₀ n₀' : Nat) (ts : List d.Ty) (cargs' : HVector toType ts),
        Func.MemTailsAt M' f o args' S' n₀ t.1 ts cargs' n₀' t.2.2.2 ∧
          cargs'.toDVals = t.2.1 ∧ n₀ - n₀' = t.2.2.1) →
      ¬ Func.TailRunsOut M' m f t.1 t.2.1 t.2.2.2)
    (fun _ _ _ hle h hw hx => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact h hw hx.down)
    fun ⟨s, dvs', δ, S₁'⟩ _ => by
      by_cases hw : ∃ (n₀ n₀' : Nat) (ts : List d.Ty) (cargs' : HVector toType ts),
        Func.MemTailsAt M' f o args' S' n₀ s ts cargs' n₀' S₁' ∧ cargs'.toDVals = dvs' ∧
          n₀ - n₀' = δ
      case neg => exact ⟨0, fun h => absurd h hw⟩
      obtain ⟨n₀, n₀', ts, cargs', ht', rfl, rfl⟩ := hw
      obtain ⟨cargs, S₁, ht₀, hcr, hS₁⟩ | ⟨hpc, r, hpu⟩ :=
        ht'.source hr hS hcalls.tailCallable hmo.2
      case inr =>
        exact absurd ⟨1, r, src (fun _ h => nomatch h)
          (.tailPickUB (n := 0) hreg hargs hT hos hpc hpu)⟩ hnu
      have hle₀ := ht₀.le
      rcases Nat.lt_or_ge N (n₀ - n₀') with hlt | hfit
      · obtain ⟨hpc, hs⟩ := ht₀.picked_of_lt (by omega)
        exact absurd (src hexh (.tailPickExh hreg hargs hT hos hpc hs (by omega))) hnx
      have ht := ht₀.at (N - (n₀ - n₀'))
      rw [Nat.sub_add_cancel hfit] at ht
      cases hg' : M'.func? s with
      | none => exact ⟨0, fun _ ⟨_, _, h, _⟩ => by simp_all⟩
      | some g₀ =>
      by_cases hgr' : g₀.results = f.results
      case neg => exact ⟨0, fun _ ⟨_, _, h, h', _⟩ => by simp_all⟩
      cases hen' : g₀.enter cargs'.toDVals with
      | error _ => exact ⟨0, fun _ ⟨_, _, h, _, h', _⟩ => by simp_all⟩
      | ok p' =>
      have hgr : ∀ {g : Func d}, M.func? s = some g → g.results = f.results :=
        fun hg => (hcalls.results hg hg').symm.trans hgr'
      obtain ⟨n₁, hn₁⟩ := Func.memCall_notExhausted_of_finite hmono hcalls hcr hS₁.exit hg' hen'
        (fun {_ _ N' r} hg hen h => hnu ⟨_, r, src (fun _ h => nomatch h)
          (.tail hreg hargs hT hos (ht₀.at N') hg (hgr hg) hen (Func.memTail_ub_of_call h))⟩)
        (fun hg hen h => hnx (src hexh
          (.tail hreg hargs hT hos ht hg (hgr hg) hen (Func.memTail_exhausted_iff.2 h))))
        (ih (N - (n₀ - n₀')) (by omega))
      refine ⟨n₁, fun _ ⟨g, p, hg, _, hen, h⟩ => ?_⟩
      rw [hg'] at hg
      cases hg
      rw [hen'] at hen
      cases hen
      exact hn₁ (Func.memTail_exhausted_iff.1 h)
  refine ⟨m + 2, fun hx => ?_⟩
  cases (Func.memStepPath_iff hexh).1 hx with
  | goto _ _ _ _ _ _ _ hc => exact hcs hc
  | @tail _ _ _ _ n' _ _ _ _ _ _ hargs'' _ _ ht hg'' hgr'' hen'' hx =>
    cases same hargs''
    obtain ⟨j, hj⟩ : ∃ j, n' = m + j := Nat.exists_eq_add_of_le (by have := ht.le; omega)
    rw [hj] at hx
    exact hm _ (hTt _ _ _ _ _ _ ht) ⟨_, _, _, _, ht, rfl, rfl⟩ (Func.TailRunsOut.down
      ⟨_, _, hg'', hgr'', hen'', hx⟩)
  | tailPickExh _ _ _ _ _ _ hn => cases hn
  | denote _ _ hT' => simp_all
  | pickExh _ _ hT' => simp_all
  | callExh _ _ hT' => simp_all
  | callRet _ _ hT' => simp_all

end Koan
