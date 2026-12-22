import Koan.Core.CallbackRules
import Koan.Execution.CallbackReplaceBody

/-!
# Replacing a core body refines every outcome through callbacks

For the core dialect, the answer that the world records determines its
choice (`answer_injective`) and the instruction rules have finitely many
outcomes (`opsTraceFinite`), so `CallbackWorld.replaceBody_refines` holds
under the guards alone: replacing a body refines every observed outcome of
its callers, divergence included, the world able to reach the changed
function through a callback.
-/

namespace Koan.Core.Callback

open Memory CallbackWorld

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (names : Nat → N) (items : RunItems)
  (access : CallbackWorld.Permissions CoreDialect)
  {G : CallInteraction.Guarded CoreDialect N (unitsOf lay)}
  {atCall : ReplacedAt CoreDialect N (unitsOf lay)} {gate : PhasesAt CoreDialect N (unitsOf lay)}

/-- Replacing a core body refines every observed outcome of its callers,
returns, UB and divergence alike. -/
theorem replaceBody_refines
    (M : Module CoreDialect) (symbol : Name) (body : Region CoreDialect) (μ : Nat → N)
    (hU : M.Unmarked) (hU' : (M.replaceBody symbol body).Unmarked)
    (guards : Conditions lay names names items surface access G atCall gate M (M.replaceBody symbol body)
      (Func.replaceBody symbol body))
    (link : ∀ g, access.exported (g.replaceBody symbol body) = access.exported g)
    (refl : ∀ vs : List (DVal CoreDialect), vs ⊑ vs)
    (trans : ∀ {ty : CoreDialect.Ty} {a b c : ⟦ty⟧}, TyRefinement.IsRefinedBy a b →
      TyRefinement.IsRefinedBy b c → TyRefinement.IsRefinedBy a c)
    (boxes : BlackBoxes lay names names items surface access M (M.replaceBody symbol body)
      (Func.replaceBody symbol body) atCall)
    {f : Func CoreDialect} (ordinary : ∀ g, g = f ∨ (∃ sym, M.func? sym = some g) →
      ∀ block ∈ g.blocks, Ordinary lay names items block.body)
    (args : HVector toType (f.params.map (·.2)))
    (entry : letI := markedOps (d := CoreDialect) lay names items
      let s := TraceState.init (RunItems.start CoreDialect lay names items)
      CallInteraction.Entry (Acts CoreDialect) G f args.toDVals s args.toDVals s)
    {out} (path : traceObservable
      (observedRuns lay names names items surface access μ (M.replaceBody symbol body) f args) out) :
    ∃ before, traceObservable (observedRuns lay names names items surface access μ M f args) before ∧
      before ⊑ out := by
  have h := @CallbackWorld.replaceBody_refines CoreDialect _ _ _ _ _ _ _ _ _ N _ lay names names items
    surface access G atCall gate (CallbackHooksLaws.of_default (d := CoreDialect) lay names items)
    TraceHooksFinite.of_default M symbol body μ _ (.inl (TraceHooksDefault.on _)) hU hU' guards link surface_monotone refl trans boxes
    ordinary answer_injective (opsTraceFinite lay names items) args entry
  exact h path

end Koan.Core.Callback
