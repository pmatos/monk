import Koan.Gpu.AsmRuns
import Koan.Core.AsmQuietRuns

/-! # The ordinary memory interpreter for an assembly-free mixed module

GPU instructions retain their work-item and memory parameters. Only assembly
requires consulting a supplied or possible world, including inside calls.
-/

namespace Koan.Gpu

open Memory

/-- Each call site in the core and GPU dialects names its callee. -/
theorem callee_ne_picked : ∀ op : CoreGpu.Op, callee? op ≠ some .picked
  | .inl op => Core.Op.callee_ne_picked op
  | .inr _ => nofun

variable [WorkItem]

@[instance_reducible] def ordinaryMemory : DialectMemDenote CoreGpu :=
  letI := Core.ordinaryMemory
  Dialect.sum.instDialectMemDenote

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem CoreGpu → N) (items : RunItems)

theorem ordinary_run_eq (M : Module CoreGpu) (f : Func CoreGpu)
    (quiet : M.table.reachesOp opAssembly f = false)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    let m := StateT (Memories N (unitsOf lay)) SetM
    let small := ordinaryMemory.denoteAt lay ρ items
    let full := DialectMemDenote.denoteAt (d := CoreGpu) lay ρ items
    @Func.run CoreGpu _ _ _ _ m _ _ small _ M f args fuel =
      @Func.run CoreGpu _ _ _ _ m _ _ full _ M f args fuel := by
  dsimp only
  let m := StateT (Memories N (unitsOf lay)) SetM
  let small := ordinaryMemory.denoteAt lay ρ items
  let full := DialectMemDenote.denoteAt (d := CoreGpu) lay ρ items
  apply @Func.run_map_of_no_reachable_op CoreGpu _ _ _ _ m m _ _ _ _ _ _ small full _ _
    (MonadMorphism.identity m) M f opAssembly callee_ne_picked quiet _ _ _ _ _ args fuel
  · intro op h
    cases op with
    | inl op => cases op <;> first | exact fun _ => rfl | cases h
    | inr op => exact fun _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun _ => rfl

/-- The same equality after initializing the module's globals and projecting
the final values, for both finite and unbounded computations. -/
theorem ordinary_memRuns_eq (M : Module CoreGpu) (f : Func CoreGpu)
    (quiet : M.table.reachesOp opAssembly f = false)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    (letI := ordinaryMemory; f.memRuns lay ρ items M args fuel) =
      f.memRuns lay ρ items M args fuel := by
  unfold Func.memRuns
  rw [ordinary_run_eq lay ρ items M f quiet args fuel]

/-- Both programs and both compared functions use the ordinary refinement
rule. Other definitions in the module are free to contain assembly. -/
structure AssemblyFreeReplacement (M : Module CoreGpu) (f g : Func CoreGpu) (b : Region CoreGpu) :
    Prop where
  caller : M.table.reachesOp opAssembly f = false
  callee : M.table.reachesOp opAssembly g = false
  newCaller : (M.replaceBody g.name b).table.reachesOp opAssembly (f.replaceBody g.name b) = false
  newCallee : (M.replaceBody g.name b).table.reachesOp opAssembly (g.replaceBody g.name b) = false

theorem quiet_memRuns (M : Module CoreGpu) (f : Func CoreGpu)
    (quiet : M.table.reachesOp opAssembly f = false) :
    (letI := ordinaryMemory; f.memRuns lay ρ items M) = f.memRuns lay ρ items M := by
  funext args fuel
  exact ordinary_memRuns_eq lay ρ items M f quiet args fuel

theorem quiet_memRunsFrom (M : Module CoreGpu) (f : Func CoreGpu)
    (quiet : M.table.reachesOp opAssembly f = false) :
    (letI := ordinaryMemory.denoteAt lay ρ items; f.memRunsFrom (Mem := N) (unit := unitsOf lay) M) =
      (letI := DialectMemDenote.denoteAt (d := CoreGpu) lay ρ items; f.memRunsFrom (Mem := N) (unit := unitsOf lay) M) := by
  funext pair fuel
  unfold Func.memRunsFrom
  rw [ordinary_run_eq lay ρ items M f quiet pair.1 fuel]


end Koan.Gpu
