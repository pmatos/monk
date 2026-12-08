import Koan.Execution.MemoryFiniteRets
import Koan.Execution.MemoryRefineDown

/-!
# A callee's budget, with ops of finitely many outcomes

A callee of the target, called on arguments and from memories that refine
the source's call's, has a budget at which it does not run out of fuel, when
the source's callee never hits UB and does not run out of fuel at its
budget. It is the same function in both modules, or a black box:

* the same function receives finitely many arguments, from finitely many
  memories, since what a call does at the places of a signature (#53) has
  finitely many outcomes, and the induction gives each a budget for its ops;
* a black box's target cannot diverge on the call's arguments and memories,
  since its source would then diverge or hit UB there.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] [TyRefinement d.Ty]

/-- A callee that both modules name, called in the target on arguments that
refine the source's call's, from memories that refine the source's call's,
has a budget at which it does not run out of fuel, when its source call
never hits UB and does not run out of fuel at `N`, what a call does at the
places of a signature is monotone and has finitely many outcomes, and the
run of its ops at `N` has such a budget from any environments and memories
that refine others (`ih`): it receives finitely many arguments, from
finitely many memories. -/
theorem Func.memCall_notExhausted_of_ops (hh : HooksStateMonotone (Memories Mem unit) d)
    (hk : HooksFinite (Memories Mem unit) d) {M M' : Module d} {N : Nat} {g : Func d}
    {body : List (Operation d)} {args args' : List (DVal d)} (hr : args ⊑ args')
    {S S' : Memories Mem unit} (hS : S ⊑ S')
    (hnu : ∀ {N' : Nat} {r : String}, ¬ (Func.memCall M N' g args body S).run (.ub r))
    (hnx : ¬ (Func.memCall M N g args body S).run (.ok (.ok .fuelExhausted)))
    (ih : ∀ (env env' : Env d) (T T' : Memories Mem unit), env.IsRefinedBy env' → T ⊑ T' →
      ¬ SomeUB (fun N => Func.memOps M N g env body T) →
      ¬ (Func.memOps M N g env body T).run (.ok (.ok .fuelExhausted)) →
      ∃ n, ¬ (Func.memOps M' n g env' body T').run (.ok (.ok .fuelExhausted))) :
    ∃ n, ¬ (Func.memCall M' n g args' body S').run (.ok (.ok .fuelExhausted)) := by
  obtain ⟨LS, hLS⟩ := hk.resultSlots g.resultAttrsAll g.results S'
  obtain ⟨LA, hLA⟩ := List.exists_cover (L := LS)
    (P := fun (p : List (Option (DVal d)) × Memories Mem unit)
        (a : List (DVal d) × Memories Mem unit) =>
      enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args' p.2.enter (.ok a))
    fun p _ => hk.enterArgs g.paramAttrsAll args' p.2.enter
  obtain ⟨m, hm⟩ := List.exists_budget (L := LA)
    (Q := fun (a : List (DVal d) × Memories Mem unit) m =>
      (∃ slots S₁, resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results
          S' (.ok (slots, S₁)) ∧
        enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args' S₁.enter
          (.ok a)) →
      ¬ (Func.memOps M' m g (g.bindParams a.1) body a.2).run (.ok (.ok .fuelExhausted)))
    (fun _ _ _ hle h hw => Func.memOps_notExhausted_up hle (h hw))
    fun ⟨a', S₂'⟩ _ => by
      by_cases hw : ∃ slots S₁, resultSlots (m := StateT (Memories Mem unit) SetM)
          g.resultAttrsAll g.results S' (.ok (slots, S₁)) ∧
        enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args' S₁.enter
          (.ok (a', S₂'))
      case neg => exact ⟨0, fun h => absurd h hw⟩
      obtain ⟨slots, S₁', hs', he'⟩ := hw
      rcases (hh.resultSlots _ _).of_ok hS hs' with ⟨r, hs⟩ | ⟨_, S₁, hs, rfl, hS₁⟩
      · exact absurd (Func.memCall_iff.2 (.slotUB hs)) (hnu (N' := 0))
      rcases (hh.enterArgs _ hr).of_ok hS₁.enter he' with ⟨r, he⟩ | ⟨a, S₂, he, ha, hS₂⟩
      · exact absurd (Func.memCall_iff.2 (.enterUB hs he)) (hnu (N' := 0))
      obtain ⟨m, hm⟩ := ih _ _ _ _ (Env.isRefinedBy_bindParams g ha) hS₂
        (fun ⟨_, _, h⟩ => hnu (Func.memCall_iff.2 (.body hs he h fun _ h => nomatch h)))
        (fun h => hnx (Func.memCall_iff.2 (.body hs he h fun _ h => nomatch h)))
      exact ⟨m, fun _ => hm⟩
  refine ⟨m, fun hx => ?_⟩
  cases Func.memCall_iff.1 hx with
  | body hs he h _ => exact hm _ (hLA _ (hLS _ hs) _ he) ⟨_, _, hs, he⟩ h

/-- A black box of the target, called on arguments that refine the source's
call's, from memories that refine the source's call's, has a budget at
which it does not run out of fuel, when the source's callee never hits UB
and does not run out of fuel at `N`. -/
theorem MemBlackBox.notExhausted {M M' : Module d} {g g' : Func d}
    (bb : MemBlackBox (Mem := Mem) (unit := unit) M M' g g') {N : Nat}
    {ts : List d.Ty} {cargs cargs' : HVector toType ts} {S₁ S₁' : Memories Mem unit}
    (hcr : cargs.Forall₂ TyRefinement.IsRefinedBy cargs') (hS₁ : S₁ ⊑ S₁')
    {p' : List (Operation d) × Env d} (hen' : g'.enter cargs'.toDVals = .ok p')
    (callUB : ∀ {p : List (Operation d) × Env d} {N' : Nat} {r : String},
      g.enter cargs.toDVals = .ok p →
      (Func.memCall M N' g cargs.toDVals p.1 S₁).run (.ub r) → False)
    (callExh : ∀ {p : List (Operation d) × Env d}, g.enter cargs.toDVals = .ok p →
      (Func.memCall M N g cargs.toDVals p.1 S₁).run (.ok (.ok .fuelExhausted)) → False) :
    ∃ n₁, ¬ (Func.memCall M' n₁ g' cargs'.toDVals p'.1 S₁').run (.ok (.ok .fuelExhausted)) := by
  have hsig := bb.sig hen'
  have inv := fun {N x} => Func.memRunsFrom_run_cast (M := M) (args := cargs) (S := S₁)
    (N := N) (x := x) hsig
  by_cases hdiv : ∀ m, (g'.memRunsFrom M' ((cargs'.cast hsig).cast bb.params.symm, S₁')
    m).outcomes .fuelExhausted
  case neg =>
    obtain ⟨m, hm⟩ := Classical.not_forall.1 hdiv
    exact ⟨m, fun h => hm (bb.target_run (x := .ok (.ok .fuelExhausted)) hen'
      (fun _ h => nomatch h) h)⟩
  exfalso
  obtain ⟨s₀, hs₀, hle⟩ := bb.refines _ _ S₁ S₁' (HVector.forall₂_cast hsig hcr) hS₁
    .fuelExhausted hdiv
  match s₀, hs₀, hle with
  | .ub r, ⟨N', hN'⟩, _ =>
    obtain ⟨p, hp, e, he, hx⟩ := inv (x := .ub r) (fun _ h => nomatch h) hN'
    match e, he, hx with
    | .ub _, he, rfl => exact callUB hp he
  | .fuelExhausted, hs₀, _ =>
    obtain ⟨p, hp, e, he, hx⟩ := inv (x := .ok (.ok .fuelExhausted))
      (fun _ h => nomatch h) (hs₀ N)
    match e, he, hx with
    | .ok (.ok .fuelExhausted), he, _ => exact callExh hp he
  | .ret _, _, hle => exact hle.elim

/-- A callee of the target, called on arguments that refine the source's
call's, from memories that refine the source's call's, has a budget at
which it does not run out of fuel, when the source's callee never hits UB
and does not run out of fuel at `N`, and the run of the same function at
`N` has such a budget (`ih`). -/
theorem Func.memCall_notExhausted_of_finite {M M' : Module d}
    (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit)
    (hh : HooksStateMonotone (Memories Mem unit) d) (hk : HooksFinite (Memories Mem unit) d)
    (hcalls : MemCallsRefined Mem unit M M')
    {N : Nat} {s : Name} {ts : List d.Ty} {cargs cargs' : HVector toType ts}
    {S₁ S₁' : Memories Mem unit} (hcr : cargs.Forall₂ TyRefinement.IsRefinedBy cargs')
    (hS₁ : S₁ ⊑ S₁') {g₀ : Func d} {p' : List (Operation d) × Env d}
    (hg' : M'.func? s = some g₀) (hen' : g₀.enter cargs'.toDVals = .ok p')
    (callUB : ∀ {g : Func d} {p : List (Operation d) × Env d} {N' : Nat} {r : String},
      M.func? s = some g → g.enter cargs.toDVals = .ok p →
      (Func.memCall M N' g cargs.toDVals p.1 S₁).run (.ub r) → False)
    (callExh : ∀ {g : Func d} {p : List (Operation d) × Env d},
      M.func? s = some g → g.enter cargs.toDVals = .ok p →
      (Func.memCall M N g cargs.toDVals p.1 S₁).run (.ok (.ok .fuelExhausted)) → False)
    (ih : ∀ (f : Func d) (env env' : Env d) (os : List (Operation d)) (S S' : Memories Mem unit),
      f.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit os → env.IsRefinedBy env' → S ⊑ S' →
      ¬ SomeUB (fun N => Func.memOps M N f env os S) →
      ¬ (Func.memOps M N f env os S).run (.ok (.ok .fuelExhausted)) →
      ∃ n, ¬ (Func.memOps M' n f env' os S').run (.ok (.ok .fuelExhausted))) :
    ∃ n₁, ¬ (Func.memCall M' n₁ g₀ cargs'.toDVals p'.1 S₁').run (.ok (.ok .fuelExhausted)) := by
  rcases hcalls.1 s with hsame | ⟨g, g', hg, hg'', bb⟩
  · have hg : M.func? s = some g₀ := hsame ▸ hg'
    obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hcr) hen'
    have hgf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact Func.memCall_notExhausted_of_ops hh hk (HVector.toDVals_isRefinedBy hcr) hS₁
      (fun h => callUB (p := (p'.1, genv)) hg hen h) (fun h => callExh (p := (p'.1, genv)) hg hen h)
      fun env env' T T' h hT => ih g₀ env env' p'.1 T T' hgf (hgf.enter hen') h hT
  · rw [hg''] at hg'
    cases hg'
    exact bb.notExhausted hcr hS₁ hen' (callUB hg) (callExh hg)

end Koan
