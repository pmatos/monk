import Koan.Gpu.AsmRuns
import Koan.Gpu.WorkGroup
import Koan.Core.AsmOrdinaryRefine
import Koan.Sum.MonotoneLaws
import Koan.Sum.RunLaws
import Koan.Sum.HookLaws
import Koan.Core.CallUnmarked

/-! # The ordinary memory interpreter for an assembly-free mixed module

GPU instructions retain their work-item and memory parameters. Only assembly
requires consulting a supplied or possible world, including inside calls.
-/

namespace Koan.Gpu

open Memory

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
    @Func.run CoreGpu _ _ _ _ m _ _ small M f args fuel _ =
      @Func.run CoreGpu _ _ _ _ m _ _ full M f args fuel _ := by
  dsimp only
  let m := StateT (Memories N (unitsOf lay)) SetM
  let small := ordinaryMemory.denoteAt lay ρ items
  let full := DialectMemDenote.denoteAt (d := CoreGpu) lay ρ items
  apply @Func.run_map_of_no_reachable_op CoreGpu _ _ _ _ m m _ _ _ _ _ _ small full _ _
    (MonadMorphism.identity m) M f opAssembly quiet _ _ _ _ _ _ args fuel
  · intro op h
    cases op with
    | inl op => cases op <;> first | exact fun _ => rfl | cases h
    | inr op => exact fun _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ _ => rfl
  · exact @MonadMorphism.MapsHooks.mk m m _ _ (MonadMorphism.identity m) CoreGpu _ _ small full
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  · exact fun _ _ _ => rfl
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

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

/-- Each ordinary instruction of the sum has the monotonicity law of
its own dialect. -/
theorem ordinary_lawfulMonotone : letI := ordinaryMemory; LawfulDialectMonotone CoreGpu :=
  letI := Core.ordinaryMemory
  letI := Core.ordinary_lawfulMonotone
  Dialect.sum.lawfulMonotone fun _ h => h

/-- The restriction's calls are monotone with memory at the places of a
signature, as the core's copies are and as `gpu`'s defaults are. -/
theorem ordinary_memHooksMonotone : letI := ordinaryMemory; MemHooksMonotone CoreGpu :=
  letI := ordinaryMemory
  ordinary_lawfulMonotone.hooksMonotone

/-- The restriction does the default at the places of each function of a
list none of whose functions holds a marker of a copy: the core does at its
unmarked places, and `gpu` everywhere. -/
theorem ordinary_memHooksDefaultOn {fs : List (Func CoreGpu)}
    (h : ∀ g ∈ fs, Core.copyFree g = true) : letI := ordinaryMemory; MemHooksDefaultOn fs := by
  letI := ordinaryMemory
  intro N _ lay ρ L g hg
  letI := Core.ordinaryMemory.denoteAt lay (ρ ∘ DialectMemOver.ofBase (base := CoreDialect) (e := GpuExt)) L
  letI := DialectMemDenote.denoteAt (d := GpuDialect) lay ρ L
  have u := fun {as : List Attr} {t : Core.Ty} =>
    Core.copyRules_unmarked (m := StateT (Memories N (unitsOf lay)) SetM) lay
      (ρ ∘ DialectMemOver.ofBase (base := CoreDialect) (e := GpuExt)) L (as := as) (t := t)
  exact Dialect.sum.hooksDefaultAt (base := CoreDialect) (e := GpuExt)
    ⟨fun as ha t => ⟨(u fun _ _ => Core.copyFree_result (h g hg) ha).1,
        (u fun _ _ => Core.copyFree_result (h g hg) ha).2.2⟩,
      fun as ha t x => (u fun _ _ => Core.copyFree_param (h g hg) ha).2.1 x⟩
    (memHooksDefault lay ρ L)

/-- What the restriction does at a place that declares no memory ignores the
memories: the core's copies do there, and `gpu` does the default. -/
theorem ordinary_placesIgnoreMemory (ρ : DialectEffects.Mem CoreGpu → N) (L : RunItems) :
    letI := ordinaryMemory.denoteAt lay ρ L
    PlacesIgnoreMemory CoreGpu N (unitsOf lay) :=
  letI := Core.ordinaryMemory
  Dialect.sum.placesIgnoreMemory lay ρ L (Core.ordinary_placesIgnoreMemory lay _ L)
    (PlacesIgnoreMemory.of_memHooksDefault memHooksDefault lay ρ L)

/-- Every op of the sum that runs by its own rule is monotone with memory, at
every width, valid or not. -/
theorem ordinary_memMonotone (op : CoreGpu.Op) (own : callee? op = none) :
    letI := ordinaryMemory; MemMonotone op := by
  letI := Core.ordinaryMemory
  intro N _ lay ρ items
  cases op with
  | inl o =>
    apply Dialect.sum.memMonotone_inl (base := CoreDialect) (e := GpuExt)
      (o := o) (N := N) (lay := lay) (ρ := ρ) (L := items)
    exact o.ordinaryMonotone own
  | inr o => exact Op.memMonotone o lay ρ items

/-- Only the core side picks a callee, using the restriction's resolver,
which is the full interpreter's. -/
theorem ordinary_memPickMonotone :
    ∀ op : CoreGpu.Op, callee? op = some .picked → letI := ordinaryMemory; MemPickMonotone op
  | .inl op, hc => by
    letI := Core.ordinaryMemory
    exact Dialect.sum.memPickMonotone_inl (Core.Op.ordinaryPickMonotone op hc)
  | .inr _, hc => nomatch hc

end Koan.Gpu
