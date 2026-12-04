import Koan.Core.AsmReadLaws
import Koan.Core.AsmScript
import Koan.Execution.TraceWorldRefine

/-!
# Matching the accesses of a reachable assembly instruction

The memory refinement interpreter names allocations from a common starting
state. Matching its handles means each operand and prior escape gives the
world the same capability in both runs. The ordered request or the private
key also checks the actual readable units. Other units may refine separately.
-/

namespace Koan.Core

open Memory

variable {N : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)
  {s t : TraceState N w}

/-- Per-instruction inputs to the world in a common allocation naming.
The state relation preserves live block shapes and frame ownership. The
temporary ordered handles include the writable capability even when the
instruction declares no reads. -/
structure AsmAccessAgrees (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (s t : TraceState N w) : Prop where
  state : s ⊑ t
  handles : (asmView μ b.decl.effects.reads s args).escaped = (asmView μ b.decl.effects.reads t args).escaped
  request : b.decl.effects.observable = true →
    asmRequest μ b rs args (asmView μ b.decl.effects.reads s args) =
      asmRequest μ b rs args (asmView μ b.decl.effects.reads t args)
  key : b.decl.effects.observable = false →
    (asmKey μ b rs args (asmView μ b.decl.effects.reads s args)).Agrees
      (asmKey μ b rs args (asmView μ b.decl.effects.reads t args))

theorem AsmAccessAgrees.views {b rs args} (h : AsmAccessAgrees μ b rs args s t) :
    asmView μ b.decl.effects.reads s args ⊑ asmView μ b.decl.effects.reads t args :=
  ⟨by simpa only [asmView_mem] using h.state.1, h.handles⟩

theorem asmWritable_refined (writes : MemSet Nat) (fresh : Bool) (h : s ⊑ t) :
    asmWritable μ writes s.mem fresh = asmWritable μ writes t.mem fresh := by
  funext (x, a)
  rcases List.IsRefinedBy.getElem? (h.1.2.1 x) a with ⟨hs, ht⟩ | ⟨bs, bt, hs, ht, blocks⟩
  · simp [asmWritable, hs, ht]
  · have size := blocks.2.2.2.1
    have empty : bs.units.isEmpty = bt.units.isEmpty := by
      apply Bool.eq_iff_iff.mpr
      rw [List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, size]
    simp only [asmWritable, hs, ht, Option.any_some, blocks.2.2.1, blocks.2.2.2.2.2.1, empty]

theorem asmAction_refined (e : Effects Nat) (h : s ⊑ t) (action : WorldAct) {target : TraceState N w}
    (acted : applyAsmAction μ e t action = some target) :
    ∃ source, applyAsmAction μ e s action = some source ∧ source ⊑ target := by
  have permission : asmActionPermitted μ e s action = asmActionPermitted μ e t action := by
    cases action <;> simp only [asmActionPermitted, h.2]
  unfold applyAsmAction at acted ⊢
  rw [permission]
  split at acted <;> rename_i cond
  · rw [ite_eq_left cond]
    exact WorldAct.apply_isRefinedBy μ h action acted
  · cases acted

/-- All the writes, frees and fresh allocations of a single response use
their ordinary memory laws, in their actual order. -/
theorem asmFold_refined {α : Type} (apply : TraceState N w → α → Option (TraceState N w))
    (step : ∀ {s t : TraceState N w}, s ⊑ t → ∀ a {target}, apply t a = some target →
      ∃ source, apply s a = some source ∧ source ⊑ target)
    (actions : List α) (h : s ⊑ t) {target : TraceState N w}
    (acted : actions.foldlM apply t = some target) :
    ∃ source, actions.foldlM apply s = some source ∧ source ⊑ target := by
  induction actions generalizing s t with
  | nil => cases acted; exact ⟨_, rfl, h⟩
  | cons a rest ih =>
    rw [List.foldlM_cons] at acted ⊢
    obtain ⟨mid, stepT, restT⟩ := Option.bind_eq_some_iff.mp acted
    obtain ⟨smid, stepS, related⟩ := step h a stepT
    obtain ⟨source, done_, final⟩ := ih related restT
    exact ⟨_, Option.bind_eq_some_iff.mpr ⟨_, stepS, done_⟩, final⟩

theorem finishAsm_refined (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    {sv tv sa ta target : TraceState N w} {vs reply}
    (initial : s ⊑ t) (handles : sv.escaped = tv.escaped) (after : sa ⊑ ta)
    (done_ : finishAsm μ b rs args t tv ta reply = some (vs, target)) :
    ∃ source, finishAsm μ b rs args s sv sa reply = some (vs, source) ∧ source ⊑ target := by
  have values : readReply μ sa rs reply = readReply μ ta rs reply := by
    simp only [readReply, TraceState.fromWorldPtr_congr μ after.2]
  have allowed (fresh : List (N × AllocId)) :
      asmEscapes μ b.decl.effects s sa fresh = asmEscapes μ b.decl.effects t ta fresh := by
    simp only [asmEscapes, initial.2, asmWritable_refined μ _ _ initial, asmWritable_refined μ _ _ after]
  unfold finishAsm at done_ ⊢
  simp only [values, after.2, handles, initial.2, allowed, Option.bind_eq_bind, Option.bind_eq_some_iff] at done_ ⊢
  obtain ⟨v, read, p, permitted, finished⟩ := done_
  cases finished
  exact ⟨_, ⟨_, read, _, permitted, rfl⟩, after.1, rfl⟩

theorem answerAsm_refined (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    {sv tv target : TraceState N w} {vs reply}
    (initial : s ⊑ t) (views : sv ⊑ tv)
    (acted : answerAsm μ b rs args t tv reply = some (vs, target)) :
    ∃ source, answerAsm μ b rs args s sv reply = some (vs, source) ∧ source ⊑ target := by
  simp only [answerAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at acted ⊢
  obtain ⟨ta, actions, finish⟩ := acted
  obtain ⟨sa, actions', related⟩ := asmFold_refined (applyAsmAction μ b.decl.effects)
    (fun h => asmAction_refined μ _ h) _ views actions
  obtain ⟨out, done_, final⟩ := finishAsm_refined μ b rs args initial views.2 related finish
  exact ⟨out, ⟨sa, actions', done_⟩, final⟩

theorem asmKeyedAction_refined (start : Nat) (e : Effects Nat) (h : s ⊑ t)
    (action : AsmAction) {target : TraceState N w}
    (acted : (action.resolve μ start t).bind (applyAsmAction μ e t) = some target) :
    ∃ source, (action.resolve μ start s).bind (applyAsmAction μ e s) = some source ∧ source ⊑ target := by
  obtain ⟨a, resolved, done_⟩ := Option.bind_eq_some_iff.mp acted
  obtain ⟨source, doneS, related⟩ := asmAction_refined μ e h a done_
  exact ⟨source, Option.bind_eq_some_iff.mpr ⟨a, asmResolveAction_congr μ _ h.2 _ ▸ resolved, doneS⟩, related⟩

theorem answerPureAsm_refined (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    {sv tv target : TraceState N w} {vs reply}
    (initial : s ⊑ t) (views : sv ⊑ tv)
    (acted : answerPureAsm μ b rs args t tv reply = some (vs, target)) :
    ∃ source, answerPureAsm μ b rs args s sv reply = some (vs, source) ∧ source ⊑ target := by
  simp only [answerPureAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at acted ⊢
  rw [views.2]
  obtain ⟨ta, actions, values, resolved, finish⟩ := acted
  obtain ⟨sa, actions', related⟩ := asmFold_refined
    (fun st a => (AsmAction.resolve μ tv.escaped.length st a).bind (applyAsmAction μ b.decl.effects st))
    (fun h => asmKeyedAction_refined μ _ _ h) _ views actions
  obtain ⟨out, done_, final⟩ := finishAsm_refined μ b rs args initial views.2 related finish
  exact ⟨out, ⟨sa, actions', values, asmResolveValue_congr μ _ related.2 ▸ resolved, done_⟩, final⟩

end Koan.Core
