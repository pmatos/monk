import Koan.Execution.CallbackObservedEnds
import Koan.Execution.CallbackDiverges

/-!
# Replacing a body refines every outcome through callbacks

At the public module entry, replacing a function's body refines every
observed outcome of its callers, the world able to reach the changed
function through a callback: a return or UB (`replaceBody_completed`), and a
divergence, silent or with acts forever (`Setting.diverges_refines`). It
holds for any hooks that obey the laws of what a call does at the places of
a signature and have finitely many outcomes (#53), with the default at
the places of the function that runs and of the module's functions where a
tail call may reach the changed function (#293).
-/

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)
  {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)}

/-- At the public module entry, replacing a body refines every observed
outcome of its callers, returns, UB and divergence alike, when the world can
reach the changed function through a callback. The ops have finitely many
outcomes, and the answer that the world records determines its choice. -/
theorem replaceBody_refines (hooks : CallbackHooksLaws lay ρ items) (hfinH : TraceHooksFinite d)
    (M : Module d) (symbol : Name) (body : Region d) (μ : Nat → N)
    {f : Func d} (h293 : TraceHooksDefaultOn (f :: M.funcs) ∨
      ∀ g, (∃ sym, M.func? sym = some g) → g = g.replaceBody symbol body)
    (hU : M.Unmarked) (hU' : (M.replaceBody symbol body).Unmarked)
    (guards : Conditions lay names ρ items surface access G atCall gate M (M.replaceBody symbol body)
      (Func.replaceBody symbol body))
    (link : ∀ g, access.exported (g.replaceBody symbol body) = access.exported g)
    (mono : surface.Monotone) (refl : ∀ vs : List (DVal d), vs ⊑ vs)
    (trans : ∀ {ty : d.Ty} {a b c : ⟦ty⟧}, TyRefinement.IsRefinedBy a b → TyRefinement.IsRefinedBy b c →
      TyRefinement.IsRefinedBy a c)
    (boxes : BlackBoxes lay names ρ items surface access M (M.replaceBody symbol body)
      (Func.replaceBody symbol body) atCall)
    (ordinary : ∀ g, g = f ∨ (∃ sym, M.func? sym = some g) →
      ∀ block ∈ g.blocks, Ordinary lay ρ items block.body)
    (encode : ∀ a b, surface.answer a = surface.answer b → a = b)
    (hops : letI := DialectTrace.traceAt (d := d) lay ρ items
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay)))
    (args : HVector toType (f.params.map (·.2)))
    (entry : letI := markedOps (d := d) lay ρ items; let s := TraceState.init (RunItems.start d lay ρ items)
      Entry (Acts d) G f args.toDVals s args.toDVals s)
    {out} (path : traceObservable (observedRuns lay names ρ items surface access μ (M.replaceBody symbol body) f args) out) :
    ∃ before, traceObservable (observedRuns lay names ρ items surface access μ M f args) before ∧ before ⊑ out := by
  by_cases complete : out.Diverges
  case neg =>
    exact replaceBody_completed lay names ρ items surface access hooks M symbol body μ h293 hU hU' guards link mono
      refl trans boxes ordinary args entry complete path
  let s := TraceState.init (RunItems.start d lay ρ items)
  have project (m : Module d) : observedRuns lay names ρ items surface access μ m f args =
      fun n => view (snapshot (d := d) lay ρ items μ) (fromEntry lay names ρ items surface access m f args.toDVals s n) :=
    funext (observed_eq_view lay names ρ items surface access μ m f args)
  rw [project] at path ⊢
  obtain ⟨target, reached, rfl⟩ := (observable_view _ _ _).1 path
  have hdiv : target.Diverges := by
    cases target <;> simp only [outcomeView, TOutcome.Diverges] at complete ⊢
  have hs := Setting.ofConditions lay names ρ items surface access hooks (h293.imp_left (·.replaceBody symbol body)) hfinH guards
    (Tables.replaceBody access M symbol body link)
    (fun x ts rs => (Module.declares_replaceBody M symbol body x ts rs).symm)
    (fun ts rs x => by rw [Module.callable_replaceBody]; exact id) hU hU' mono refl boxes ordinary
    encode hops
  obtain ⟨before, source, refines⟩ := hs.diverges_refines (.inl rfl) (refl _)
    (TraceState.isRefinedBy_refl _) entry hdiv reached
  exact ⟨outcomeView _ before, (observable_view _ _ _).2 ⟨before, source, rfl⟩,
    outcomeView_refines _ (snapshot_refines lay ρ items μ trans) refines⟩

end Koan.CallbackWorld
