import Koan.Execution.MemoryFiniteCall

/-!
# A tail call's budget, with ops of finitely many outcomes

A case of `Func.memOps_notExhausted_of_finite`
(`Koan.Execution.MemoryFiniteDown`). A tail call (ADR-2026-11-09-1553) runs
its callee in its caller's place, from the memories with the caller's frame
left and a fresh one entered, where its callee receives its arguments
through their places, with the callee's end the caller's. Its callee
has a budget as a call's has (`Koan.Execution.MemoryFiniteCall`). So a tail
call of finitely many callees, arguments and memories, each with a budget
for its callee, has the largest of them, plus the steps it takes before its
callee's, as a budget at which the target's run does not run out of fuel.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] [TyRefinement d.Ty]

/-- A tail call of a callee that both modules name, in the target on
arguments that refine the source's, from memories that refine the source's,
has a budget at which it does not run out of fuel, when the source's tail
call never hits UB and does not run out of fuel at `N`, what a call does at
the places of a signature is monotone and has finitely many outcomes, and
the run of its callee's ops at `N` has such a budget from any environments
and memories that refine others (`ih`): its callee receives finitely many
arguments, from finitely many memories. -/
theorem Func.memTail_notExhausted_of_ops (hh : HooksStateMonotone (Memories Mem unit) d)
    (hk : HooksFinite (Memories Mem unit) d) {M M' : Module d} {N : Nat} {g : Func d}
    {body : List (Operation d)} {args args' : List (DVal d)} (hr : args ⊑ args')
    {S S' : Memories Mem unit} (hS : S ⊑ S')
    (hnu : ∀ {N' : Nat} {r : String}, ¬ (Func.memTail M N' g args body S).run (.ub r))
    (hnx : ¬ (Func.memTail M N g args body S).run (.ok (.ok .fuelExhausted)))
    (ih : ∀ (env env' : Env d) (T T' : Memories Mem unit), env.IsRefinedBy env' → T ⊑ T' →
      ¬ SomeUB (fun N => Func.memOps M N g env body T) →
      ¬ (Func.memOps M N g env body T).run (.ok (.ok .fuelExhausted)) →
      ∃ n, ¬ (Func.memOps M' n g env' body T').run (.ok (.ok .fuelExhausted))) :
    ∃ n, ¬ (Func.memTail M' n g args' body S').run (.ok (.ok .fuelExhausted)) := by
  obtain ⟨LA, hLA⟩ := hk.enterArgs g.paramAttrsAll args' S'.exit.enter
  obtain ⟨m, hm⟩ := List.exists_budget (L := LA)
    (Q := fun (a : List (DVal d) × Memories Mem unit) m =>
      enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args' S'.exit.enter
          (.ok a) →
        ¬ (Func.memOps M' m g (g.bindParams a.1) body a.2).run (.ok (.ok .fuelExhausted)))
    (fun _ _ _ hle h hw => Func.memOps_notExhausted_up hle (h hw))
    fun ⟨a', S₂'⟩ _ => by
      by_cases he' : enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args'
          S'.exit.enter (.ok (a', S₂'))
      case neg => exact ⟨0, fun h => absurd h he'⟩
      rcases (hh.enterArgs _ hr).of_ok hS.exit.enter he' with ⟨r, he⟩ | ⟨a, S₂, he, ha, hS₂⟩
      · exact absurd (Func.memTail_iff.2 (.inl ⟨r, he, rfl⟩)) (hnu (N' := 0))
      obtain ⟨m, hm⟩ := ih _ _ _ _ (Env.isRefinedBy_bindParams g ha) hS₂
        (fun ⟨_, _, h⟩ => hnu (Func.memTail_iff.2 (.inr ⟨_, _, he, h⟩)))
        (fun h => hnx (Func.memTail_iff.2 (.inr ⟨_, _, he, h⟩)))
      exact ⟨m, fun _ => hm⟩
  refine ⟨m, fun hx => ?_⟩
  rcases Func.memTail_iff.1 hx with ⟨_, _, hE⟩ | ⟨a, S₂, he, h⟩
  · cases hE
  · exact hm _ (hLA _ he) he h

/-- A tail call's callee in the target, on arguments that refine the
source's, from memories that refine the source's, has a budget at which it
does not run out of fuel, when the source's callee never hits UB and does
not run out of fuel at `N`, and the run of the same function at `N` has
such a budget (`ih`). A black box speaks of whole calls, so a tail call of
one asks for the default hooks at the places of both modules' functions,
under which a call is the tail call's callee with its frame then left
(#260, #293). -/
theorem Func.memTail_notExhausted_of_finite {M M' : Module d}
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit)
    (hh : HooksStateMonotone (Memories Mem unit) d) (hk : HooksFinite (Memories Mem unit) d)
    (hd : M.HooksDefaultOn₂ (StateT (Memories Mem unit) SetM) M' ∨ ∀ s, M.func? s = M'.func? s)
    (hcalls : MemCallsRefined Mem unit M M')
    {N : Nat} {s : Name} {ts : List d.Ty} {cargs cargs' : HVector toType ts}
    {S₁ S₁' : Memories Mem unit} (hcr : cargs.Forall₂ TyRefinement.IsRefinedBy cargs')
    (hS₁ : S₁ ⊑ S₁') {g₀ : Func d} {p' : List (Operation d) × Env d}
    (hg' : M'.func? s = some g₀) (hen' : g₀.enter cargs'.toDVals = .ok p')
    (tailUB : ∀ {g : Func d} {p : List (Operation d) × Env d} {N' : Nat} {r : String},
      M.func? s = some g → g.enter cargs.toDVals = .ok p →
      (Func.memTail M N' g cargs.toDVals p.1 S₁).run (.ub r) → False)
    (tailExh : ∀ {g : Func d} {p : List (Operation d) × Env d},
      M.func? s = some g → g.enter cargs.toDVals = .ok p →
      (Func.memTail M N g cargs.toDVals p.1 S₁).run (.ok (.ok .fuelExhausted)) → False)
    (ih : ∀ (f : Func d) (env env' : Env d) (os : List (Operation d)) (S S' : Memories Mem unit),
      f.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit os → env.IsRefinedBy env' → S ⊑ S' →
      ¬ SomeUB (fun N => Func.memOps M N f env os S) →
      ¬ (Func.memOps M N f env os S).run (.ok (.ok .fuelExhausted)) →
      ∃ n, ¬ (Func.memOps M' n f env' os S').run (.ok (.ok .fuelExhausted))) :
    ∃ n₁, ¬ (Func.memTail M' n₁ g₀ cargs'.toDVals p'.1 S₁').run (.ok (.ok .fuelExhausted)) := by
  by_cases hsame : M'.func? s = M.func? s
  · have hg : M.func? s = some g₀ := hsame ▸ hg'
    obtain ⟨genv, hen, hgenv⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hcr) hen'
    have hgf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact Func.memTail_notExhausted_of_ops hh hk (HVector.toDVals_isRefinedBy hcr) hS₁
      (fun h => tailUB (p := (p'.1, genv)) hg hen h) (tailExh (p := (p'.1, genv)) hg hen)
      fun env env' T T' he hT => ih g₀ env env' p'.1 T T' hgf (hgf.enter hen') he hT
  rcases hcalls.1 s with h | ⟨g, g', hg, hg'', bb⟩
  · exact absurd h hsame
  rcases hd with hd | hall
  case inr => exact absurd (hall s).symm hsame
  rw [hg''] at hg'
  cases hg'
  obtain ⟨n₁, h₁⟩ := bb.notExhausted (N := N) hcr hS₁.exit hen'
    (fun {p _ r} hen h => tailUB (p := p) hg hen (by
      rw [Func.memCall_eq_tail (hd.1.func hg) M _ hen] at h
      rcases (SetM.run_map _ _ _).1 h with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, hu, he⟩
      · cases he
      · cases he
      · cases he
        exact hu))
    (fun {p} hen h => tailExh (p := p) hg hen (by
      rw [Func.memCall_eq_tail (hd.1.func hg) M _ hen] at h
      rcases (SetM.run_map _ _ _).1 h with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
      · match r, hr, he with
        | .fuelExhausted, hr, _ => exact hr
        | .ret _, _, he => cases he
      · cases he
      · cases he))
  refine ⟨n₁, fun h => h₁ ?_⟩
  rw [Func.memCall_eq_tail (hd.2.func hg'') M' _ hen']
  exact (SetM.run_map _ _ _).2 (.inl ⟨_, h, rfl⟩)

/-- A path of a tail call of `f`, with `n` steps for its callee, to the
symbol `s` on the arguments `dvs`, from the memories `S₁`, that runs out of
fuel in the callee. -/
def Func.TailRunsOut (M : Module d) (n : Nat) (f : Func d) (s : Name) (dvs : List (DVal d))
    (S₁ : Memories Mem unit) : Prop :=
  ∃ g p, M.func? s = some g ∧ g.results = f.results ∧ g.enter dvs = .ok p ∧
    (Func.memTail M n g dvs p.1 S₁).run (.ok (.ok .fuelExhausted))

omit [TyRefinement d.Ty] in
/-- A tail call that runs out of fuel with more steps for its callee runs
out of fuel with fewer. -/
theorem Func.TailRunsOut.down {M : Module d} {n j : Nat} {f : Func d} {s : Name}
    {dvs : List (DVal d)} {S₁ : Memories Mem unit} (h : Func.TailRunsOut M (n + j) f s dvs S₁) :
    Func.TailRunsOut M n f s dvs S₁ := by
  obtain ⟨g, p, hg, hgr, hen, hx⟩ := h
  refine ⟨g, p, hg, hgr, hen, ?_⟩
  rcases Func.memTail_iff.1 hx with ⟨_, _, hE⟩ | ⟨a, S₂, he, hr⟩
  · cases hE
  · exact Func.memTail_iff.2 (.inr ⟨a, S₂, he, Func.memOps_exhausted_down M n j _ _ _ _ hr⟩)

/-- A tail call of the ops `o :: os`, whose source run with memory never
hits UB and does not run out of fuel at `N + 1`, has a budget at which the
target's run of the same ops does not run out of fuel, from an environment
and memories that refine the source's, when its rule that picks a callee
has finitely many outcomes, and the run at each budget up to `N` of each
function has such a budget (`ih`). -/
theorem Func.memOps_notExhausted_tail {M M' : Module d}
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit)
    (hh : HooksStateMonotone (Memories Mem unit) d)
    (hd : M.HooksDefaultOn₂ (StateT (Memories Mem unit) SetM) M' ∨ ∀ s, M.func? s = M'.func? s)
    (hfin : OpsFinite d Mem unit)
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
      obtain ⟨n₁, hn₁⟩ := Func.memTail_notExhausted_of_finite hmono hh hfin.2.2 hd hcalls hcr hS₁ hg' hen'
        (fun {_ _ N' r} hg hen h => hnu ⟨_, r, src (fun _ h => nomatch h)
          (.tail hreg hargs hT hos (ht₀.at N') hg (hgr hg) hen h)⟩)
        (fun hg hen h => hnx (src hexh (.tail hreg hargs hT hos ht hg (hgr hg) hen h)))
        (ih (N - (n₀ - n₀')) (by omega))
      refine ⟨n₁, fun _ ⟨g, p, hg, _, hen, h⟩ => ?_⟩
      rw [hg'] at hg
      cases hg
      rw [hen'] at hen
      cases hen
      exact hn₁ h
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
