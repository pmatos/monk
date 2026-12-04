import Koan.Core.AsmMatchRuns

/-! A private prefix allocation changes the returned program pointer.
The observable world receives the same ordinal in each run, and its result
is read back as the allocation belonging to each particular program. -/

namespace KoanTest.AsmRelocated

open Koan Koan.Core Koan.Memory

private def unit (_ : Nat) := 8
private def dataByte (v : Nat) : Block 8 := ⟨.heap, 1, [.bits v], true, none, false⟩
private def state (blocks : List (Block 8)) (id : Nat) : TraceState Nat unit :=
  ⟨Memories.empty.set 0 ⟨blocks⟩, [(0, id)]⟩

private def source := state [dataByte 7] 0
private def target := state [dataByte 83, dataByte 7] 1
private def move : Renaming Nat := fun n a => if n = 0 ∧ a = 0 then some 1 else none
private def ptr (a : Nat) : DVal CoreDialect := ⟨.ptr 0, (.value ⟨some a, -4⟩ : PoisonOr Pointer)⟩
private def block : AsmBlock := ⟨"host","return","",[],.explicit [.reads (.these [0]), .observable]⟩
private def view (s : TraceState Nat unit) (a : Nat) := asmView id block.decl.effects.reads s [ptr a]

private theorem slot {n a b} (mapped : move n a = some b) : n = 0 ∧ a = 0 ∧ b = 1 := by
  unfold move at mapped
  split at mapped <;> rename_i cond
  · exact ⟨cond.1, cond.2, (Option.some.inj mapped).symm⟩
  · cases mapped

private theorem names : move.Injective := fun _ _ _ _ a b => (slot a).2.1.trans (slot b).2.1.symm

private theorem mem : AsmMemoryUnder id move source.mem target.mem where
  blocks := by
    intro n a b mapped
    obtain ⟨rfl,rfl,rfl⟩ := slot mapped
    exact ⟨rfl,rfl,rfl,rfl,trivial,fun _ => ⟨rfl,trivial⟩⟩
  const := by
    intro n a b mapped u v found got
    obtain ⟨rfl,rfl,rfl⟩ := slot mapped
    cases found; cases got; rfl
  covers := by
    intro n a b mapped u found live x p has
    obtain ⟨rfl,rfl,rfl⟩ := slot mapped
    cases found
    contradiction

private theorem initial : AsmStateUnder id move source target := ⟨mem, rfl⟩
private theorem viewSource : view source 0 = source := by
  change asmReach id _ source 0 = source
  rw [asmReach.eq_def, dite_eq_left (by change 0 < 1; decide)]
  change asmReach id _ source 1 = source
  rw [asmReach.eq_def, dite_eq_right (by change ¬1 < 1; decide)]
private theorem viewTarget : view target 1 = target := by
  change asmReach id _ target 0 = target
  rw [asmReach.eq_def, dite_eq_left (by change 0 < 1; decide)]
  change asmReach id _ target 1 = target
  rw [asmReach.eq_def, dite_eq_right (by change ¬1 < 1; decide)]

private theorem access : AsmAccessUnder id move block [.ptr 0] [ptr 0] [ptr 1] source target where
  injective := names
  operands := rfl
  escaped := rfl
  view := by change AsmHandlesUnder move (view source 0).escaped (view target 1).escaped; rw [viewSource, viewTarget]; rfl
  ordered := fun _ => by
    change asmRequest id _ _ _ (view source 0) = asmRequest id _ _ _ (view target 1)
    rw [viewSource, viewTarget]
    rfl
  keyed := nofun

private def world : AsmOracle Nat := ⟨fun _ => none, fun _ => rfl⟩

/-- Each reference in the result and all final observed memory use the
new numbering, while the actual event and its answer are identical. -/
example {out} (runs : traceAsm id world block [.ptr 0] [ptr 1] target out) :
    AsmPathUnder id move (traceAsm id world block [.ptr 0] [ptr 0]) source out := by
  apply traceAsm_under id world world block _ _ _ access initial _ (fun _ _ _ => rfl) runs
  change AsmCapabilitiesUnder id move _ (view source 0) (view target 1)
  rw [viewSource, viewTarget]
  exact AsmCapabilitiesUnder.readOnly id rfl rfl initial

example : (answerAsm id block [.ptr 0] [ptr 0] source source ([ptr 0], [])).map Prod.fst = some [ptr 0] := rfl
example : (answerAsm id block [.ptr 0] [ptr 1] target target ([ptr 0], [])).map Prod.fst = some [ptr 1] := rfl

end KoanTest.AsmRelocated
