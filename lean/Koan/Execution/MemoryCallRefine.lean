import Koan.Execution.MemoryBlackBox
import Koan.Execution.MemoryCallPlaces

/-!
# A call with memory, refined

A call with memory runs its dialect's hooks around its callee's ops
(`Func.MemCallPath`). When the hooks are monotone with memory
(`HooksStateMonotone`), a call on arguments that refine others, from
memories that refine others, is allowed by the call on those others
whenever its callee's ops are, from any environment and memories that
refine others:

* both make their result slots by the same computation, so from memories
  that refine the target's, the source makes the target's slots, with
  memories that the target's refine, or hits UB;
* the source's callee receives arguments that the target's refine, with
  memories that the target's refine, or the source hits UB;
* the source's ops, on an environment that the target's refines, allow the
  target's;
* the source's call gives results that the target's refine, with the same
  slots, or hits UB; and leaving a frame keeps refinement.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] [TyRefinement d.Ty]

/-- A path of a call in the target, on arguments that refine the source's
and from memories that refine the source's, is allowed by the source's
call, when the hooks are monotone with memory and each path of the
callee's ops in the target, from an environment and memories that refine
others, is allowed by its ops from those others. -/
theorem Func.memCall_allowed (hh : HooksStateMonotone (Memories Mem unit) d) {M M' : Module d}
    {n : Nat} {g : Func d} {body : List (Operation d)} {args args' : List (DVal d)}
    (hr : args ⊑ args') {S S' : Memories Mem unit} (hS : S ⊑ S')
    (h : ∀ env env' : Env d, env.IsRefinedBy env' → ∀ T T' : Memories Mem unit, T ⊑ T' →
      ∀ e₀, (Func.memOps M' n g env' body T').run e₀ →
        MemAllowed (fun N => Func.memOps M N g env body T) e₀)
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memCall M' n g args' body S').run e') :
    MemAllowed (fun N => Func.memCall M N g args body S) e' := by
  have ub : ∀ {N r}, (Func.memCall M N g args body S).run (.ub r) →
      MemAllowed (fun N => Func.memCall M N g args body S) e' :=
    fun hN => MemAllowed.of_someUB ⟨_, _, hN⟩ _
  have slots : ∀ {slots' : List (Option (DVal d))} {S₁' : Memories Mem unit},
      resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results S'
        (.ok (slots', S₁')) →
      MemAllowed (fun N => Func.memCall M N g args body S) e' ∨
        ∃ S₁, resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results S
          (.ok (slots', S₁)) ∧ S₁ ⊑ S₁' := fun hs' => by
    rcases (hh.resultSlots _ _).of_ok hS hs' with ⟨r, hs⟩ | ⟨_, S₁, hs, rfl, hS₁⟩
    · exact .inl (ub (N := 0) (Func.memCall_iff.2 (.slotUB hs)))
    · exact .inr ⟨S₁, hs, hS₁⟩
  have enter : ∀ {slots : List (Option (DVal d))} {S₁ S₁' : Memories Mem unit}
      {a' : List (DVal d)} {S₂' : Memories Mem unit},
      resultSlots (m := StateT (Memories Mem unit) SetM) g.resultAttrsAll g.results S
        (.ok (slots, S₁)) → S₁ ⊑ S₁' →
      enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args' S₁'.enter
        (.ok (a', S₂')) →
      MemAllowed (fun N => Func.memCall M N g args body S) e' ∨
        ∃ a S₂, enterArgs (m := StateT (Memories Mem unit) SetM) g.paramAttrsAll args S₁.enter
          (.ok (a, S₂)) ∧ a ⊑ a' ∧ S₂ ⊑ S₂' := fun hs hS₁ he₁' => by
    rcases (hh.enterArgs _ hr).of_ok hS₁.enter he₁' with ⟨r, he₁⟩ | ⟨a, S₂, he₁, ha, hS₂⟩
    · exact .inl (ub (N := 0) (Func.memCall_iff.2 (.enterUB hs he₁)))
    · exact .inr ⟨a, S₂, he₁, ha, hS₂⟩
  cases Func.memCall_iff.1 he' with
  | slotUB hs' =>
    obtain ⟨r, hs⟩ := (hh.resultSlots _ _).of_ub hS hs'
    exact ub (N := 0) (Func.memCall_iff.2 (.slotUB hs))
  | enterUB hs' he₁' =>
    rcases slots hs' with hu | ⟨S₁, hs, hS₁⟩
    · exact hu
    obtain ⟨r, he₁⟩ := (hh.enterArgs _ hr).of_ub hS₁.enter he₁'
    exact ub (N := 0) (Func.memCall_iff.2 (.enterUB hs he₁))
  | body hs' he₁' hb' hne =>
    rcases slots hs' with hu | ⟨S₁, hs, hS₁⟩
    · exact hu
    rcases enter hs hS₁ he₁' with hu | ⟨a, S₂, he₁, ha, hS₂⟩
    · exact hu
    have hall := h _ _ (Env.isRefinedBy_bindParams g ha) _ _ hS₂ _ hb'
    match e', hall, hne with
    | .ok (.ok .fuelExhausted), _, _ | .ok (.error _), _, _ => trivial
    | .ub _, ⟨N, r, hN⟩, _ => exact ub (Func.memCall_iff.2 (.body hs he₁ hN fun _ h => nomatch h))
    | .ok (.ok (.ret p)), _, hne => exact absurd rfl (hne p)
  | leaveUB hs' he₁' hb' hc' =>
    rcases slots hs' with hu | ⟨S₁, hs, hS₁⟩
    · exact hu
    rcases enter hs hS₁ he₁' with hu | ⟨a, S₂, he₁, ha, hS₂⟩
    · exact hu
    rcases h _ _ (Env.isRefinedBy_bindParams g ha) _ _ hS₂ _ hb' with
      ⟨N, r, hN⟩ | ⟨N, ⟨vs, T⟩, k, hN, hle⟩
    · exact ub (Func.memCall_iff.2 (.body hs he₁ hN fun _ h => nomatch h))
    obtain ⟨r, hc⟩ := (hh.leaveResults _ _ hle.1).of_ub hle.2 hc'
    exact ub (Func.memCall_iff.2 (.leaveUB hs he₁ hN hc))
  | ret hs' he₁' hb' hc' =>
    rcases slots hs' with hu | ⟨S₁, hs, hS₁⟩
    · exact hu
    rcases enter hs hS₁ he₁' with hu | ⟨a, S₂, he₁, ha, hS₂⟩
    · exact hu
    rcases h _ _ (Env.isRefinedBy_bindParams g ha) _ _ hS₂ _ hb' with
      ⟨N, r, hN⟩ | ⟨N, ⟨vs, T⟩, k, hN, hle⟩
    · exact .inl ⟨N, r, Func.memCall_iff.2 (.body hs he₁ hN fun _ h => nomatch h)⟩
    rcases (hh.leaveResults _ _ hle.1).of_ok hle.2 hc' with ⟨r, hc⟩ | ⟨ws, S₄, hc, hws, hS₄⟩
    · exact .inl ⟨N, r, Func.memCall_iff.2 (.leaveUB hs he₁ hN hc)⟩
    · exact .inr ⟨N, (ws, S₄.exit), k, Func.memCall_iff.2 (.ret hs he₁ hN hc), hws, hS₄.exit⟩

end Koan
