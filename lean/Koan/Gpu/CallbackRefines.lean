import Koan.Gpu.CallbackRules
import Koan.Execution.CallbackReplaceBody
import Koan.Execution.CallbackHooksLift

/-!
# Replacing a core and GPU body refines every outcome through callbacks

For combined core and GPU modules, the answer that the world records
determines its choice (`answer_injective`) and the instruction rules have
finitely many outcomes (`opsTraceFinite`), so
`CallbackWorld.replaceBody_refines` holds under the guards alone: replacing a
body refines every observed outcome of its callers, divergence included, the
world able to reach the changed function through a callback. A call runs the core's `byval` and `sret` copies by lifting their rules
with memory (`CallbackHooksLaws.ofLift`); until a black box can speak of a
tail call (#293), the function that runs and the module's functions hold no
such marker (`Core.copyFree`).
-/

namespace Koan.Gpu.Callback

open Memory CallbackWorld

variable [WorkItem] {N : Type} [DecidableEq N] (lay : N → MemLayout)
  (names : DialectEffects.Mem CoreGpu → N) (items : RunItems) (access : CallbackWorld.Permissions CoreGpu)
  {G : CallInteraction.Guarded CoreGpu N (unitsOf lay)}
  {atCall : ReplacedAt CoreGpu N (unitsOf lay)} {gate : PhasesAt CoreGpu N (unitsOf lay)}

/-- Replacing a core and GPU body refines every observed outcome of its
callers, returns, UB and divergence alike. -/
theorem replaceBody_refines
    (M : Module CoreGpu) (symbol : Name) (body : Region CoreGpu) (μ : Nat → N)
    (hU : M.Unmarked) (hU' : (M.replaceBody symbol body).Unmarked)
    (guards : Conditions lay (fun n => names (.inl n)) names items surface access G atCall gate M
      (M.replaceBody symbol body) (Func.replaceBody symbol body))
    (link : ∀ g, access.exported (g.replaceBody symbol body) = access.exported g)
    (refl : ∀ vs : List (DVal CoreGpu), vs ⊑ vs)
    (trans : ∀ {ty : CoreGpu.Ty} {a b c : ⟦ty⟧}, TyRefinement.IsRefinedBy a b →
      TyRefinement.IsRefinedBy b c → TyRefinement.IsRefinedBy a c)
    (boxes : BlackBoxes lay (fun n => names (.inl n)) names items surface access M
      (M.replaceBody symbol body) (Func.replaceBody symbol body) atCall)
    {f : Func CoreGpu} (ordinary : ∀ g, g = f ∨ (∃ sym, M.func? sym = some g) →
      ∀ block ∈ g.blocks, Ordinary lay names items block.body)
    (copies : ∀ g ∈ f :: M.funcs, Core.copyFree g = true)
    (args : HVector toType (f.params.map (·.2)))
    (entry : letI := markedOps (d := CoreGpu) lay names items
      let s := TraceState.init (RunItems.start CoreGpu lay names items)
      CallInteraction.Entry (Acts CoreGpu) G f args.toDVals s args.toDVals s)
    {out} (path : traceObservable
      (observedRuns lay (fun n => names (.inl n)) names items surface access μ (M.replaceBody symbol body)
        f args) out) :
    ∃ before, traceObservable
      (observedRuns lay (fun n => names (.inl n)) names items surface access μ M f args) before ∧
      before ⊑ out := by
  letI := ordinaryMemory
  have h := @CallbackWorld.replaceBody_refines CoreGpu _ _ _ _ _ _ _ _ _ N _ lay (fun n => names (.inl n))
    names items surface access G atCall gate (CallbackHooksLaws.ofLift (d := CoreGpu) lay names items traceHooksLift
      ordinary_memHooksMonotone)
    traceHooksLaws.finite M symbol body μ _ (.inl (traceHooksDefaultOn copies)) hU hU' guards link surface_monotone refl
    trans boxes ordinary answer_injective (opsTraceFinite lay names items) args entry
  exact h path

end Koan.Gpu.Callback
