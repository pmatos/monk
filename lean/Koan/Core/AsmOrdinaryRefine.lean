import Koan.Core.AsmQuietRuns
import Koan.Core.MemoryRuns
import Koan.Core.CallUnmarked
import Koan.Core.CallCopyPlaces

/-! # Unconditional argument refinement for an assembly-free entry

Ordinary operations keep their memory refinement law. The assembly-free
projection establishes the same result for a function and its reachable
callees, even if a separate function in the module uses arbitrary assembly.
-/

namespace Koan.Core

open Memory

/-- All instructions are monotone in the restriction. Assembly contributes
no ordinary execution, and the explicit reachability proof keeps that case
out of each function to which the law is applied. -/
theorem Op.ordinaryMonotone (op : Op) (own : callee? (d := CoreDialect) op = none) :
    letI := ordinaryMemory; MemMonotone (d := CoreDialect) op := by
  intro N _ lay ρ items
  cases op with
  | asmBlock b ts rs =>
    intro args other refined
    constructor
    · intro _ s t related e impossible
      exact impossible.elim
    · intro term
      cases term
  | _ => exact Op.memMonotone_of_noAssembly _ rfl own lay ρ items

/-- The restriction resolves an indirect callee as the full interpreter
does, so its selection keeps the full interpreter's monotonicity. -/
theorem Op.ordinaryPickMonotone (op : Op) (picked : callee? (d := CoreDialect) op = some .picked) :
    letI := ordinaryMemory; MemPickMonotone (d := CoreDialect) op :=
  op_memPickMonotone op picked

/-- The state-free core rules also lift into the ordinary restriction on
every operation to which the full interpreter's lifting law applies. -/
theorem Op.ordinary_liftsSetM (op : Op) (mem : op.touchesMemory = false) (items : op.readsItems = false) :
    letI := ordinaryMemory; OpLiftsSetM (d := CoreDialect) op := by
  intro N _ lay ρ lookup args
  cases op <;> first | exact Op.liftsSetM _ mem items lay ρ lookup args | cases mem

/-- The restriction copies a call's `byval` arguments and `sret` results as
the full interpreter does (#53), so what a call does at the places of a
signature is monotone with memory there too. -/
theorem ordinary_memHooksMonotone : letI := ordinaryMemory; MemHooksMonotone CoreDialect := by
  letI := ordinaryMemory
  intro N _ lay ρ L
  exact Core.memHooksMonotone lay ρ L

/-- The restriction does the default at the places of each function of a
list none of whose functions holds a marker of a copy, as the full
interpreter does. -/
theorem ordinary_memHooksDefaultOn {fs : List (Func CoreDialect)}
    (h : ∀ g ∈ fs, copyFree g = true) : letI := ordinaryMemory; MemHooksDefaultOn fs := by
  letI := ordinaryMemory
  intro N _ lay ρ L g hg
  exact hooksDefaultAt_of_copyFree (m := StateT (Memories N (unitsOf lay)) SetM) lay ρ L _ (h g hg)

/-- What the restriction does at a place that declares no memory ignores
the memories, as in the full interpreter. -/
theorem ordinary_placesIgnoreMemory {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : Mem → N) (L : RunItems) :
    letI := ordinaryMemory.denoteAt lay ρ L
    PlacesIgnoreMemory CoreDialect N (unitsOf lay) := by
  letI := ordinaryMemory.denoteAt lay ρ L
  exact Core.placesIgnoreMemory lay ρ L

theorem ordinary_lawfulMonotone :
    letI := ordinaryMemory; LawfulDialectMonotone CoreDialect :=
  letI := ordinaryMemory
  ⟨fun op _ own => op.ordinaryMonotone own, fun op _ picked => op.ordinaryPickMonotone picked,
    ordinary_memHooksMonotone⟩

theorem ordinary_args_refined {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : Mem → N) (items : RunItems) (M : Module CoreDialect) (f : Func CoreDialect)
    {a a' : HVector toType (f.params.map (·.2))} (h : a.Forall₂ TyRefinement.IsRefinedBy a') :
    letI := ordinaryMemory
    observable (f.memRuns lay ρ items M a) ⊑ observable (f.memRuns lay ρ items M a') := by
  letI := ordinaryMemory
  letI := ordinaryMemory.denoteAt lay ρ items
  have monotone : ∀ g : Func CoreDialect, g.MemOpsMonotone N (unitsOf lay) :=
    fun _ _ _ o _ => ⟨fun hc => o.op.ordinaryMonotone hc lay ρ items,
      fun hc => o.op.ordinaryPickMonotone hc lay ρ items⟩
  exact @Func.memRuns_isRefinedBy_of_from CoreDialect _ _ _ _ _ ordinaryMemory _ N _ lay ρ items
    M M f f a a' (Func.memRunsFrom_args_isRefinedBy M
    (fun g _ => monotone g) (ordinary_memHooksMonotone lay ρ items)
    f (monotone f) h (Memories.isRefinedBy_refl _))

/-- From any argument refinement, the full runs of an entry are refined
when no accessible call site reaches assembly. -/
theorem args_isRefinedBy_of_no_reachable_assembly {N : Type} [DecidableEq N] (lay : N → MemLayout)
    (ρ : Mem → N) (items : RunItems) (M : Module CoreDialect) (f : Func CoreDialect)
    (quiet : reachesAssembly M.table f = false)
    {a a' : HVector toType (f.params.map (·.2))} (h : a.Forall₂ TyRefinement.IsRefinedBy a') :
    observable (f.memRuns lay ρ items M a) ⊑ observable (f.memRuns lay ρ items M a') := by
  have eqRuns (args : HVector toType (f.params.map (·.2))) :
      (letI := ordinaryMemory; f.memRuns lay ρ items M args) = f.memRuns lay ρ items M args :=
    funext (ordinary_memRuns_eq lay ρ items M f quiet args)
  have transfer {x y x' y' : Nat → Run (List (DVal CoreDialect))}
      (hx : x = x') (hy : y = y') (refines : observable x ⊑ observable y) : observable x' ⊑ observable y' := by
    cases hx; cases hy; exact refines
  exact transfer (eqRuns a) (eqRuns a') (ordinary_args_refined lay ρ items M f h)

end Koan.Core
