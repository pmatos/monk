import Koan.Execution.MemoryTailRefine
import Koan.Execution.MemoryCallRefine

/-!
# A callee's return or UB with memory, allowed

The pieces of the proof that every return and UB of the target with memory
is allowed (`Koan.Execution.MemoryRefineUp`) that are about one call:

* ops that are monotone with memory, and functions whose ops are;
* how the target's runs are related to the source's (`MemTailCase`). A
  tail call's callee keeps its frame, which the call that began the chain
  of tail calls leaves (#53's stage 3b), and a black box speaks only of the
  memories after a call's frame is left. So, when the places of both modules'
  functions do the default, runs
  of ops are related by their memories once the innermost frame is left;
  when every call names the same function in both modules, by their
  memories in full, which the places of a call's results read;
* a call's callee, which the source allows in its frame: the same
  function, by the induction, or a black box;
* a tail call's callee, which the source allows as its ops are related:
  the same function, by the induction, from the memories with the caller's
  frame left, which keeps refinement, once its callee receives its
  arguments through their places, which are monotone; or, with the default at those places, a black box, whose call from those memories is the tail call's callee with its
  frame then left (`Func.memCall_eq_tail`). The human ruled on #260 on
  2026-12-09 that a tail call of a black box keeps this interim hypothesis;
  #293 tracks a black box's statement of a tail run, which would remove it.
-/

namespace Koan

open SetM Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)] [TyRefinement d.Ty]

omit [DecidableEq Mem] [DecidableEq d.Ty] [DialectCall d] in
variable (Mem unit) in
/-- Every op of `os` that runs by its own rule, an op with no callee, is
monotone with memory, and so is the rule of every op of `os`
whose callee is picked. -/
def MemMonotoneOps (os : List (Operation d)) : Prop :=
  ∀ o ∈ os, (callee? o.op = none →
    OpMemMonotone (σ := Memories Mem unit) o.op) ∧
    (callee? o.op = some .picked → OpMemPickMonotone (σ := Memories Mem unit) o.op)

omit [DecidableEq Mem] [DecidableEq d.Ty] in
variable (Mem unit) in
/-- Every op of the function `f` that runs by its own rule is monotone with
memory. -/
def Func.MemOpsMonotone (f : Func d) : Prop :=
  ∀ b ∈ f.blocks, MemMonotoneOps Mem unit b.body

/-- A run of `f` starts at the ops of one of its blocks. -/
theorem Func.MemOpsMonotone.enter {f : Func d} (hf : f.MemOpsMonotone Mem unit)
    {dvs : List (DVal d)} {p : List (Operation d) × Env d} (hen : f.enter dvs = .ok p) :
    MemMonotoneOps Mem unit p.1 := by
  obtain ⟨e, he, -, -, rfl⟩ := Func.enter_eq_ok hen
  exact hf e (List.mem_of_mem_head? he)

/-- A jump of `f` goes to the ops of one of its blocks. -/
theorem Func.MemOpsMonotone.jump {f : Func d} (hf : f.MemOpsMonotone Mem unit) {env : Env d}
    {succs : List Succ} {i : Nat} {b : Block d} {env₁ : Env d}
    (hj : f.jump env succs i = .ok (b, env₁)) : MemMonotoneOps Mem unit b.body := by
  obtain ⟨s, vs, -, hb, -⟩ := Func.jump_eq_ok hj
  exact hf b (Func.block?_some hb).1

variable (Mem unit) in
/-- How the target's runs of ops with memory are related to the source's
(#53's stage 3b): with the default hooks at the places of both modules'
functions, by the memories once the innermost frame is left,
`F = Memories.exit`; or, when every call names
the same function in both modules, by the memories in full, `F = id`. A
tail call's callee keeps its frame, which the call that began the chain
leaves, and a black box speaks only of the memories after it; so a tail
call of a black box is related only once that frame is left. -/
def MemTailCase (M M' : Module d) (F : Memories Mem unit → Memories Mem unit) : Prop :=
  (F = Memories.exit ∧ M.HooksDefaultOn₂ (StateT (Memories Mem unit) SetM) M') ∨
    (F = id ∧ ∀ s, M.func? s = M'.func? s)

omit [DecidableEq d.Ty] [DialectCall d] [TyRefinement d.Ty] in
/-- Either interim hypothesis of a tail call gives a way to relate runs. -/
theorem MemTailCase.of_or {M M' : Module d}
    (hd : M.HooksDefaultOn₂ (StateT (Memories Mem unit) SetM) M' ∨ ∀ s, M.func? s = M'.func? s) :
    ∃ F, MemTailCase Mem unit M M' F :=
  hd.elim (fun hd => ⟨_, .inl ⟨rfl, hd⟩⟩) fun hall => ⟨_, .inr ⟨rfl, hall⟩⟩

omit [DecidableEq d.Ty] [DialectCall d] [TyRefinement d.Ty] in
/-- Either interim hypothesis of a tail call, the first with the default
hooks at the places of the function that runs too, gives a way to relate
runs, and what a call of that function needs of it. -/
theorem MemTailCase.of_or_at {M M' : Module d} {f : Func d}
    (hd : (M.HooksDefaultOn₂ (StateT (Memories Mem unit) SetM) M' ∧
        f.HooksDefaultAt (StateT (Memories Mem unit) SetM)) ∨ ∀ s, M.func? s = M'.func? s) :
    ∃ F, MemTailCase Mem unit M M' F ∧
      ((F = Memories.exit ∧ f.HooksDefaultAt (StateT (Memories Mem unit) SetM)) ∨ F = id) :=
  hd.elim (fun h => ⟨_, .inl ⟨rfl, h.1⟩, .inl ⟨rfl, h.2⟩⟩) fun hall => ⟨_, .inr ⟨rfl, hall⟩, .inr rfl⟩

omit [DecidableEq d.Ty] [DialectCall d] [TyRefinement d.Ty] in
/-- The way of relating runs keeps refinement of memories. -/
theorem MemTailCase.mono {M M' : Module d} {F : Memories Mem unit → Memories Mem unit}
    (hF : MemTailCase Mem unit M M' F) {S S' : Memories Mem unit} (h : S ⊑ S') : F S ⊑ F S' := by
  rcases hF with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact h.exit
  · exact h

/-- A return or UB of a call of `g` in the target is allowed by the call in
the source, when its body's is once the memories are related as `F` says:
with the default hooks at `g`'s places a call leaves the body's frame, and
the call's memories are the body's with that frame left; otherwise the
call's places are monotone (`Func.memCall_allowed`). -/
theorem Func.memCall_allowedOut {M M' : Module d} {F : Memories Mem unit → Memories Mem unit}
    {g : Func d} (hF : (F = Memories.exit ∧ g.HooksDefaultAt (StateT (Memories Mem unit) SetM)) ∨ F = id)
    (hh : HooksStateMonotone (Memories Mem unit) d)
    {n : Nat} {body : List (Operation d)} {args args' : List (DVal d)}
    (hr : args ⊑ args') {genv genv' : Env d} (hen : g.enter args = .ok (body, genv))
    (hen' : g.enter args' = .ok (body, genv')) (henv : genv.IsRefinedBy genv')
    {S S' : Memories Mem unit} (hS : S ⊑ S')
    (h : ∀ env env' : Env d, env.IsRefinedBy env' → ∀ T T' : Memories Mem unit, T ⊑ T' →
      ∀ e₀, (Func.memOps M' n g env' body T').run e₀ →
        MemAllowedOut F (fun N => Func.memOps M N g env body T) e₀)
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memCall M' n g args' body S').run e') :
    MemAllowed (fun N => Func.memCall M N g args body S) e' := by
  rcases hF with ⟨rfl, hd⟩ | rfl
  · rw [Func.memCall_eq_default hd M' n hen' S'] at he'
    obtain ⟨e₀, he₀, rfl⟩ := run_outMem_inv (F := Memories.exit) he'
    have hsrc : (fun N => Func.memCall M N g args body S) =
        fun N => Result.mapVal (outMem Memories.exit) <$> Func.memOps M N g genv body S.enter :=
      funext fun N => Func.memCall_eq_default hd M N hen S
    rw [hsrc]
    exact (h genv genv' henv _ _ hS.enter e₀ he₀).to_map
  · exact Func.memCall_allowed hh hr hS
      (fun env env' he T T' hT e₀ he₀ => MemAllowedOut.id_iff.1 (h env env' he T T' hT e₀ he₀)) he'

/-- A path of a tail call in the target, on arguments that refine the
source's and from memories that refine the source's, is allowed by the
source's tail call once the memories are related as `F` says, when the
places are monotone with memory and its callee's ops are, from any
environment and memories that refine others: from the memories with the
caller's frame left, which keep refinement, the source's callee receives
arguments that the target's refine, with memories that the target's
refine, or the source hits UB. -/
theorem Func.memTail_allowedOut (hh : HooksStateMonotone (Memories Mem unit) d)
    {M M' : Module d} {F : Memories Mem unit → Memories Mem unit} {n : Nat} {g : Func d}
    {body : List (Operation d)} {args args' : List (DVal d)} (hr : args ⊑ args')
    {S S' : Memories Mem unit} (hS : S ⊑ S')
    (h : ∀ env env' : Env d, env.IsRefinedBy env' → ∀ T T' : Memories Mem unit, T ⊑ T' →
      ∀ e₀, (Func.memOps M' n g env' body T').run e₀ →
        MemAllowedOut F (fun N => Func.memOps M N g env body T) e₀)
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memTail M' n g args' body S').run e') :
    MemAllowedOut F (fun N => Func.memTail M N g args body S) e' := by
  rcases Func.memTail_iff.1 he' with ⟨_, he₁', rfl⟩ | ⟨a', S₂', he₁', hb'⟩
  · obtain ⟨r, he₁⟩ := (hh.enterArgs _ hr).of_ub hS.exit.enter he₁'
    exact MemAllowedOut.of_someUB ⟨0, r, Func.memTail_iff.2 (.inl ⟨r, he₁, rfl⟩)⟩ _
  rcases (hh.enterArgs _ hr).of_ok hS.exit.enter he₁' with ⟨r, he₁⟩ | ⟨a, S₂, he₁, ha, hS₂⟩
  · exact MemAllowedOut.of_someUB ⟨0, r, Func.memTail_iff.2 (.inl ⟨r, he₁, rfl⟩)⟩ _
  exact (h _ _ (Env.isRefinedBy_bindParams g ha) _ _ hS₂ _ hb').of_runs
    fun _ _ hx => Func.memTail_iff.2 (.inr ⟨a, S₂, he₁, hx⟩)

/-- A return or UB of a call's callee in the target, in its frame, is
allowed by the source's callee in its frame, when the callee's body is
allowed by the induction `ih` once the memories are related as `F` says:
the same function, or a black box. -/
theorem MemCallsRefined.callee_allowed {M M' : Module d} {F : Memories Mem unit → Memories Mem unit}
    (hF : MemTailCase Mem unit M M' F)
    (hc : MemCallsRefined Mem unit M M') (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit)
    (hh : HooksStateMonotone (Memories Mem unit) d)
    {s : Name} {g₀ : Func d} (hg' : M'.func? s = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {S S' : Memories Mem unit} (hS : S ⊑ S') {p' : List (Operation d) × Env d}
    (hen' : g₀.enter args'.toDVals = .ok p') {n : Nat}
    (ih : g₀.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit p'.1 → ∀ (env env' : Env d),
      env.IsRefinedBy env' → ∀ (T T' : Memories Mem unit), T ⊑ T' →
      ∀ e', (Func.memOps M' n g₀ env' p'.1 T').run e' →
        MemAllowedOut F (fun N => Func.memOps M N g₀ env p'.1 T) e')
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memCall M' n g₀ args'.toDVals p'.1 S').run e')
    (hne : Ev.NotStuck e') (hexh : e' ≠ .ok (.ok .fuelExhausted)) :
    ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      MemAllowed (fun N => Func.memCall M N g args.toDVals p.1 S) e' := by
  rcases hc.1 s with hsame | ⟨g, g', hg, hg'', bb⟩
  · obtain ⟨genv, hen, hgenv⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hg : M.func? s = some g₀ := hsame ▸ hg'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact ⟨g₀, (p'.1, genv), hg, hen, Func.memCall_allowedOut
      (hF.imp (fun h => ⟨h.1, h.2.2.func hg'⟩) (·.1)) hh
      (HVector.toDVals_isRefinedBy hr) hen hen' hgenv hS (ih hf (hf.enter hen')) he'⟩
  · rw [hg''] at hg'
    cases hg'
    obtain ⟨p, hen, hm⟩ := bb.allowed hr hS hen' he' hne hexh
    exact ⟨g, p, hg, hen, hm⟩

/-- A return or UB of a tail call's callee in the target is allowed by the
source's callee, once the memories are related as `F` says, from memories
of which the target's refine the source's: the same function, whose
places are monotone (`Func.memTail_allowedOut`); or, with the default hooks
at the places of both modules' functions, a black box, whose call from the
memories with the caller's frame left is the tail call's callee with its frame then left
(`Func.memCall_eq_tail`). -/
theorem MemCallsRefined.tail_callee_allowed {M M' : Module d}
    {F : Memories Mem unit → Memories Mem unit} (hF : MemTailCase Mem unit M M' F)
    (hc : MemCallsRefined Mem unit M M') (hmono : ∀ g ∈ M.funcs, g.MemOpsMonotone Mem unit)
    (hh : HooksStateMonotone (Memories Mem unit) d) {s : Name} {g₀ : Func d} (hg' : M'.func? s = some g₀) {ts : List d.Ty}
    {args args' : HVector toType ts} (hr : args.Forall₂ TyRefinement.IsRefinedBy args')
    {S S' : Memories Mem unit} (hS : S ⊑ S') {p' : List (Operation d) × Env d}
    (hen' : g₀.enter args'.toDVals = .ok p') {n : Nat}
    (ih : g₀.MemOpsMonotone Mem unit → MemMonotoneOps Mem unit p'.1 → ∀ (env env' : Env d),
      env.IsRefinedBy env' → ∀ (T T' : Memories Mem unit), T ⊑ T' →
      ∀ e', (Func.memOps M' n g₀ env' p'.1 T').run e' →
        MemAllowedOut F (fun N => Func.memOps M N g₀ env p'.1 T) e')
    {e' : Ev (Except Stuck (Result ((List (DVal d) × Memories Mem unit) × Nat)))}
    (he' : (Func.memTail M' n g₀ args'.toDVals p'.1 S').run e')
    (hne : Ev.NotStuck e') (hexh : e' ≠ .ok (.ok .fuelExhausted)) :
    ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      MemAllowedOut F (fun N => Func.memTail M N g args.toDVals p.1 S) e' := by
  have same : M.func? s = some g₀ → ∃ g p, M.func? s = some g ∧ g.enter args.toDVals = .ok p ∧
      MemAllowedOut F (fun N => Func.memTail M N g args.toDVals p.1 S) e' := fun hg => by
    obtain ⟨genv, hen, -⟩ := Func.enter_isRefinedBy (HVector.toDVals_isRefinedBy hr) hen'
    have hf := hmono g₀ (List.mem_of_find?_eq_some hg)
    exact ⟨g₀, (p'.1, genv), hg, hen, Func.memTail_allowedOut hh
      (HVector.toDVals_isRefinedBy hr) hS (ih hf (hf.enter hen')) he'⟩
  rcases hc.1 s with hsame | ⟨g, g', hg, hg'', bb⟩
  · exact same (hsame ▸ hg')
  rcases hF with ⟨rfl, hd⟩ | ⟨rfl, hall⟩
  case inr => exact same ((hall s).trans hg')
  rw [hg''] at hg'
  cases hg'
  have hcall : (Func.memCall M' n g₀ args'.toDVals p'.1 S'.exit).run (Ev.outMem Memories.exit e') := by
    rw [Func.memCall_eq_tail (hd.2.func hg'') M' n hen' S']
    exact run_outMem he'
  obtain ⟨hne₀, hexh₀⟩ := Ev.outMem_good (F := Memories.exit) hne hexh
  obtain ⟨⟨body, genv⟩, hen, hm⟩ := bb.allowed hr hS.exit hen' hcall hne₀ hexh₀
  refine ⟨g, (body, genv), hg, hen, MemAllowedOut.of_map ?_⟩
  have hsrc : (fun N => Result.mapVal (outMem Memories.exit) <$>
      Func.memTail M N g args.toDVals body S) =
      fun N => Func.memCall M N g args.toDVals body S.exit :=
    funext fun N => (Func.memCall_eq_tail (hd.1.func hg) M N hen S).symm
  rw [hsrc]
  exact hm

end Koan
