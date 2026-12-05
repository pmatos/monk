import Koan.Core.AsmProgress
import Koan.Core.AsmMemoryLaws
import Koan.Execution.MemoryFinite

/-! A concrete reason the refinement premise for a world operation must
account for which allocations the world can reach. -/

namespace KoanTest.AsmGuarantees

open Koan Koan.Core Koan.Memory

private abbrev width (_ : Nat) := 8
private def mem (v : BitVec 8) : Memories Nat width :=
  Memories.empty.set 0 ⟨[⟨.stack, 1, [.bits v], true, none, false⟩]⟩
private def block : AsmBlock := ⟨"host", "update", "", [], .explicit [.writes (.these [0]), .observable]⟩
private def source : HVector toType [Ty.ptr 0] := .cons .poison .nil
private def target : HVector toType [Ty.ptr 0] := .cons (.value ⟨some 0, 0⟩) .nil

private theorem sourceView : asmView id block.decl.effects.reads (TraceState.init (mem 7)) source.toDVals =
    TraceState.init (mem 7) := by
  unfold asmView
  rw [asmReach.eq_def, dite_eq_right (by decide)]
  rfl

private theorem targetView : asmView id block.decl.effects.reads (TraceState.init (mem 7)) target.toDVals =
    ⟨mem 7, [(0, 0)]⟩ := by
  unfold asmView
  rw [asmReach.eq_def, dite_eq_left (by decide)]
  change asmReach id _ ⟨mem 7, [(0, 0)]⟩ 1 = _
  rw [asmReach.eq_def, dite_eq_right (by decide)]

private theorem targetWrite : asmMemoryStep id block _ [] target (mem 7) (.ok (.nil, mem 9)) := by
  let s := TraceState.init (mem 7)
  let view := asmView id block.decl.effects.reads s target.toDVals
  let reply : Reply × List WorldAct := ([], [.store 0 0 [.bits 9]])
  let next : TraceState Nat width := ⟨mem 9, [(0, 0)]⟩
  refine ⟨next, ⟨AsmOracle.constant (.ub ""), [⟨asmRequest id block [] target.toDVals view, .returned reply⟩],
    Or.inl ⟨reply, [], next, ?_, rfl⟩⟩, rfl⟩
  rw [targetView]
  rfl

private theorem noActions {ws : List WorldAct} {after : TraceState Nat width}
    (acted : ws.foldlM (applyAsmAction id block.decl.effects) (TraceState.init (mem 7)) = some after) :
    after = TraceState.init (mem 7) := by
  cases ws with
  | nil => exact (Option.some.inj acted).symm
  | cons a rest =>
    have denied : applyAsmAction id block.decl.effects (TraceState.init (mem 7)) a = none := by
      cases a <;> rfl
    rw [List.foldlM_cons] at acted
    change (applyAsmAction id block.decl.effects (TraceState.init (mem 7)) a).bind _ = some after at acted
    rw [denied] at acted
    cases acted

private theorem sourceKeeps {vs : HVector toType ([] : List Ty)} {after}
    (acted : asmMemoryStep id block _ [] source (mem 7) (.ok (vs, after))) : after = mem 7 := by
  obtain ⟨final, ⟨oracle, tr, path⟩, rfl⟩ := acted
  change traceAsm id oracle block [] source.toDVals (TraceState.init (mem 7)) (.ok (vs.toDVals, tr, final)) at path
  unfold traceAsm at path
  rw [ite_eq_left (by rfl)] at path
  rcases path with ⟨a, _, _, h, he⟩ | ⟨_, _, he⟩
  · cases he
    simp only [answerAsm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, acts, finish⟩ := h
    rw [sourceView] at acts
    exact (finishAsm_mem id finish).trans (congrArg TraceState.mem (noActions acts))
  · cases he

/-- A defined pointer grants write access to one private byte. A poison
operand grants none. Both inputs are related by ordinary poison refinement. -/
theorem assembly_needs_access_agreement :
    ¬ StateRefinedBy (HVector.Forall₂ TyRefinement.IsRefinedBy)
      (asmMemoryStep id block _ [] source) (asmMemoryStep (w := width) id block _ [] target) := by
  intro mono
  obtain ⟨e, allowed, refines⟩ := mono (mem 7) (mem 7) (Memories.isRefinedBy_refl _) _ targetWrite
  cases e with
  | ub r => exact Bool.noConfusion ((asmMemoryStep_ub_iff id block _ [] source (mem 7) r).mp allowed)
  | ok pair =>
    obtain ⟨vs, after⟩ := pair
    have same := sourceKeeps allowed
    have h : after ⊑ mem 9 := refines.2
    rw [same] at h
    have units := ((h.2.1 0).1.2.2.2.2.2.2 rfl).1
    have denied : (MemUnit.bits (9 : BitVec 8)) ≠ .bits 7 := by decide
    exact denied units

example : source.Forall₂ TyRefinement.IsRefinedBy target := ⟨trivial, trivial⟩

private def allocate : AsmBlock := ⟨"host", "allocate", "", [], .explicit [.allocates (.these [0]), .observable]⟩
private def heap (n : Nat) : Memories Nat width := (Memories.empty.alloc 0 .heap n 1).2

private theorem allocatesAnySize (n : Nat) : asmMemoryStep id allocate [] [] .nil .empty (.ok (.nil, heap n)) := by
  let s : TraceState Nat width := TraceState.init Memories.empty
  let view := asmView id allocate.decl.effects.reads s []
  let reply : Reply × List WorldAct := ([], [.alloc 0 n 0])
  let final : TraceState Nat width := ⟨heap n, [(0, 0)]⟩
  refine ⟨final, ⟨AsmOracle.constant (.ub ""), [⟨asmRequest id allocate [] [] view, .returned reply⟩],
    Or.inl ⟨reply, [], final, ?_, rfl⟩⟩, rfl⟩
  change answerAsm id allocate [] [] s view reply = _
  have hv : view = s := by
    unfold view asmView
    rw [asmReach.eq_def, dite_eq_right (by decide)]
    rfl
  rw [hv]
  rfl

/-- Quantifying over all permitted responses has infinitely many possible
memory states, even for one instruction with no operands or results. -/
theorem assembly_without_world_can_have_infinitely_many_outcomes :
    ¬ FinitelyMany (asmMemoryStep (w := width) id allocate [] [] .nil) := by
  intro finite
  obtain ⟨xs, covers⟩ := finite Memories.empty
  let size (pair : HVector toType ([] : List Ty) × Memories Nat width) :=
    (((pair.2.mem 0).blocks[0]?).map (·.units.length)).getD 0
  let bound := (xs.map size).max?.getD 0
  have reached := covers _ (allocatesAnySize (bound + 1))
  have memSize := List.mem_map_of_mem (f := size) reached
  have le := List.le_max?_getD_of_mem (k := 0) memSize
  change size (.nil, heap (bound + 1)) ≤ bound at le
  have actual : size (.nil, heap (bound + 1)) = bound + 1 := by
    change ((some (List.replicate (bound + 1) (MemUnit.poison : MemUnit 8)).length).getD 0) = _
    simp
  omega

end KoanTest.AsmGuarantees
