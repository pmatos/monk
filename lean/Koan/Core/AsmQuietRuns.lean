import Koan.Core.AsmRuns
import Koan.Execution.ReachOp
import Koan.Core.EffectLaws

/-! # The ordinary memory interpreter for an assembly-free entry

An assembly-free entry and its callees have the same run in the full memory
interpreter and its ordinary-instruction restriction, from every initial
memory. This is the restriction used to transfer finite-tree results.
-/

namespace Koan.Core

open Memory

/-- The restriction to ordinary instructions uses the same memory rules as
the full interpreter. Assembly itself has no computation in this restriction. -/
@[instance_reducible] def ordinaryMemory : DialectMemDenote CoreDialect :=
  ⟨fun lay ρ items => memDenoteIn lay ρ items fun _ _ _ => False⟩

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : Mem → N) (items : RunItems)

theorem ordinary_run_eq (M : Module CoreDialect) (f : Func CoreDialect)
    (quiet : reachesAssembly M.table f = false)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    let m := StateT (Memories N (unitsOf lay)) SetM
    let small := ordinaryMemory.denoteAt lay ρ items
    let full := memDenoteAt lay ρ items
    @Func.run CoreDialect _ _ _ _ m _ _ small M f args fuel _ =
      @Func.run CoreDialect _ _ _ _ m _ _ full M f args fuel _ := by
  dsimp only
  let m := StateT (Memories N (unitsOf lay)) SetM
  let small := ordinaryMemory.denoteAt lay ρ items
  let full := memDenoteAt lay ρ items
  apply @Func.run_map_of_no_reachable_op CoreDialect _ _ _ _ m m _ _ _ _ _ _ small full _ _
    (MonadMorphism.identity m) M f Op.isAssembly quiet _ _ _ _ _ _ args fuel
  · intro op h
    cases op <;> first | exact fun _ => rfl | cases h
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ _ => rfl
  · exact @MonadMorphism.MapsHooks.mk m m _ _ (MonadMorphism.identity m) CoreDialect _ _ small full
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  · exact fun _ _ _ => rfl
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The same equality after initializing the module's globals and projecting
the final values, for both finite and unbounded computations. -/
theorem ordinary_memRuns_eq (M : Module CoreDialect) (f : Func CoreDialect)
    (quiet : reachesAssembly M.table f = false)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    (letI := ordinaryMemory; f.memRuns lay ρ items M args fuel) =
      f.memRuns lay ρ items M args fuel := by
  unfold Func.memRuns
  rw [ordinary_run_eq lay ρ items M f quiet args fuel]

end Koan.Core
