import Koan.Execution.CallbackDiverges
import Koan.Execution.CallbackSelf

/-!
# A module compared with itself through a divergence

The assumptions of the divergence proof can hold together: with the same
module on both sides and no function renamed, `CallbackSelf`'s equality
guards, tables and black boxes give the `Setting` (`Setting.self`), once
calls enter their callees in one way (`EntersOnce`), the ops and the hooks
have finitely many outcomes, and the world's recorded answer determines its
choice. Every diverging outcome of a module's entry is then refined by
one of the same entry (`diverges_refines_self`).
-/

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

/-- A module compared with itself, with equality guards, is a setting of the
divergence proof. -/
theorem Setting.self (hooks : CallbackHooksLaws lay ρ items)
    (once : letI := markedOps (d := d) lay ρ items; EntersOnce (Step (Acts d)) N (unitsOf lay) d)
    (hfinH : TraceHooksFinite d) (M : Module d) (hU : M.Unmarked)
    (values : ∀ {ty : d.Ty} (v : ⟦ty⟧), TyRefinement.IsRefinedBy v v)
    (acts : ∀ a : Acts d, a ⊑ a) (mono : surface.Monotone)
    {f : Func d} (ordinary : ∀ g, g = f ∨ (∃ sym, M.func? sym = some g) →
      ∀ block ∈ g.blocks, Ordinary lay ρ items block.body)
    (encode : ∀ a b, surface.answer a = surface.answer b → a = b)
    (hops : letI := DialectTrace.traceAt (d := d) lay ρ items
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay))) :
    Setting lay names ρ items surface access (fun c c' => c = c') (fun _ => ExtAgree.always)
      (sameGate lay) M M id (fun g => g = f ∨ ∃ sym, M.func? sym = some g) :=
  Setting.ofConditions lay names ρ items surface access hooks (.inr fun _ _ => rfl) hfinH
    (Conditions.self lay names ρ items surface access M (fun _ => ExtAgree.always) values acts once)
    (Tables.self access M) (fun _ _ _ => rfl) (fun _ _ _ h => h) hU hU mono (dvals_refl values)
    (BlackBoxes.self lay names ρ items surface access M (fun _ => ExtAgree.always)) ordinary
    encode hops

/-- Every diverging outcome of a module's entry is refined by one of the
same entry. -/
theorem diverges_refines_self (hooks : CallbackHooksLaws lay ρ items)
    (once : letI := markedOps (d := d) lay ρ items; EntersOnce (Step (Acts d)) N (unitsOf lay) d)
    (hfinH : TraceHooksFinite d) (M : Module d) (hU : M.Unmarked)
    (values : ∀ {ty : d.Ty} (v : ⟦ty⟧), TyRefinement.IsRefinedBy v v)
    (acts : ∀ a : Acts d, a ⊑ a) (mono : surface.Monotone)
    {f : Func d} (ordinary : ∀ g, g = f ∨ (∃ sym, M.func? sym = some g) →
      ∀ block ∈ g.blocks, Ordinary lay ρ items block.body)
    (encode : ∀ a b, surface.answer a = surface.answer b → a = b)
    (hops : letI := DialectTrace.traceAt (d := d) lay ρ items
      OpsTraceFinite d (DialectTrace.Event d) (DialectTrace.Answer d) (TraceState N (unitsOf lay)))
    {vals : List (DVal d)} {s : TraceState N (unitsOf lay)} {out} (hdiv : out.Diverges)
    (path : traceObservable (fromEntry lay names ρ items surface access M f vals s) out) :
    ∃ before, traceObservable (fromEntry lay names ρ items surface access M f vals s) before ∧
      before ⊑ out :=
  letI := markedOps (d := d) lay ρ items
  (Setting.self lay names ρ items surface access hooks once hfinH M hU values acts mono ordinary encode
    hops).diverges_refines (.inl rfl) (dvals_refl values vals) (TraceState.isRefinedBy_refl s)
    (entry_self once) hdiv path

end Koan.CallbackWorld
