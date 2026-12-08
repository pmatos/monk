import Koan.Core.AsmQuietRuns
import Koan.Execution.MemoryModes

/-!
# The core dialect in the tree of choices

The core dialect's rules run in the tree of choices. Each op runs its rule,
the same rule that the set monad's semantics runs; an op without rules ends
its path with no outcome, for that op, as the set monad gives it none
(`docs/decisions/koan-ref.md#an-op-without-rules`). `koan-ref` reports such a
path as an error.

`koan-ref run` runs the core with memory, in the state layer over the tree of
choices, where the run's memories have their layout entries, the run names
the core's memories and gives each op the items of its module. Each op runs
by its rule with memory in that layer, as it does in the core's semantics
with memory in the layer over the set monad, and `toSet` through the layer
keeps choice, UB, allocation, loads, stores, exposing and turning integers
back into pointers, so it maps the one to the
other at every layout and naming of the core's memories and every record
of items. The modes of the next section walk the run in that layer.
-/

namespace Koan.Core

open Memory

/-- The core dialect's rules in the tree of choices. An op without rules
ends its path with no outcome, and names itself. -/
instance : DialectDenote CoreDialect (ChoiceTree Op) := denoteIn fun op => .noOutcome op

/-- The core dialect's semantics in the state layer over the tree of
choices, where a run's memories have the layout entries `lay`, the run
names the core's memory `x` as `ρ x` and gives each op the items `L`: each
op runs by its rule with memory in the layer, and an op with no rule ends
its path with no outcome. -/
@[instance_reducible] def memTreeDenote {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : Mem → N) (L : RunItems) :
    DialectDenote CoreDialect (StateT (Memories N (unitsOf lay)) (ChoiceTree Op)) :=
  memDenoteIn lay ρ L fun op _ => ChoiceTree.noOutcome op

/-- The core's semantics over the tree does the default at the places of a
signature: no slot, and each argument and result as it is. -/
instance memTreeHooks {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : Mem → N)
    (L : RunItems) :
    @HooksDefault CoreDialect _ _ (StateT (Memories N (unitsOf lay)) (ChoiceTree Op)) _
      (memTreeDenote lay ρ L) :=
  letI := memTreeDenote lay ρ L
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

variable {N : Type} [DecidableEq N] (lay : N → MemLayout)

/-- The core's semantics in the layer over the tree of choices denotes its
semantics with memory, wherever a run names the core's memories, whatever
their entries, whatever the items it gives: `toSet` through the layer keeps
choice and UB, op by op. -/
theorem ordinary_memMapsDenote (ρ : DialectEffects.Mem CoreDialect → N) (L : RunItems) :
    letI := ordinaryMemory
    letI := memTreeDenote lay ρ L
    MemMapsDenote (d := CoreDialect) lay (ε := Op) ρ L :=
  memDenoteIn_mapsDenote lay ρ L (ChoiceTree.toSetState Op _) (ChoiceTree.toSetState_keeps Op _)
    (fun x k size al => ChoiceTree.toSetMorphism.state_alloc x k size al)
    (fun x p k al => ChoiceTree.toSetMorphism.state_load ChoiceTree.toSet_keeps.ub x p k al)
    (fun x p us al => ChoiceTree.toSetMorphism.state_store ChoiceTree.toSet_keeps.ub x p us al)
    (fun x g P p => ChoiceTree.toSetMorphism.state_expose ChoiceTree.toSet_keeps.ub x g P p)
    (fun x k P i => ChoiceTree.toSetMorphism.state_fromAddr x k P i)
    (fun op _ => ChoiceTree.noOutcome op) (fun _ _ _ => False) fun _ => rfl

/-- Exhaustive finite trees denote the full memory semantics of an entry
whose own instructions and reachable callees contain no assembly. -/
theorem memTree_toSet_of_no_reachable_assembly (ρ : Mem → N) (items : RunItems)
    (M : Module CoreDialect) (f : Func CoreDialect) (quiet : reachesAssembly M.table f = false)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    letI := memTreeDenote lay ρ items
    (f.memTree (ε := Op) (unitsOf lay) (RunItems.start CoreDialect lay ρ items) M args fuel).toSet =
      f.memRuns lay ρ items M args fuel := by
  rw [← ordinary_memRuns_eq lay ρ items M f quiet args fuel]
  letI := ordinaryMemory
  letI := memTreeDenote lay ρ items
  exact Func.memTree_toSet lay ρ items (ordinary_memMapsDenote lay ρ items) M f args fuel

end Koan.Core
