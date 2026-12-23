import Koan.Execution.TraceHooks
import Koan.Execution.TraceHooksMonotone
import Koan.Execution.TraceHooksSilent
import Koan.Execution.TraceObligationLaws

/-!
# A dialect's hooks in the traced layer

The traced theorems about a dialect's runs, wherever a run names its
memories, take what they ask of the places of a call (#53) at every
naming: that what a call does there shows nothing (`TraceHooksSilent`), or
is monotone (`TraceHooksMonotone`), in the dialect's traced layer. Each
holds in the traced layer of marked traces, where each act is an act of the
marked trace (`TraceHooksSilent.stepAt`, `TraceHooksMonotone.stepAt`), and
each holds of a dialect whose hooks do the default there
(`TraceHooksSilent.of_default`, `TraceHooksMonotone.of_default`).
-/

namespace Koan

open Memory

section

variable {A σ α β : Type} [HRefinement A A] [HRefinement σ σ]

/-- A computation that refines another still does when each act of its
traces is an act of the marked trace. -/
theorem TraceRefinedBy.mapActs {r : α → β → Prop} {c : TraceM A σ α} {c' : TraceM A σ β}
    (h : TraceRefinedBy r c c') :
    TraceRefinedBy r (TraceM.mapActs (fun a => [Step.act a]) c)
      (TraceM.mapActs (fun a => [Step.act a]) c') := by
  rintro s s' hS e' ⟨e₀', hc, rfl⟩
  obtain ⟨e₀, hc₀, hle⟩ := h s s' hS e₀' hc
  exact ⟨_, ⟨e₀, hc₀, rfl⟩, hle.mapActs⟩

end

/-- A computation that shows nothing still does when each act of its traces
is an act of the marked trace. -/
theorem Silent.mapActs {A B σ α : Type} {g : A → List B} {x : TraceM A σ α} (h : Silent x) :
    Silent (TraceM.mapActs g x) := by
  rintro s e ⟨e', hx, rfl⟩
  rw [TraceEnd.trace_mapActs, h s e' hx]
  rfl

variable (d : Dialect) [TyDenote d.Ty] [DialectSignature d] [DialectEffects d] [DialectTrace d]

/-- What a call does at the places of a signature shows nothing in the
dialect's traced layer, wherever a run names its memories. -/
def TraceHooksSilent : Prop :=
  ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
    (L : RunItems),
    letI := DialectTrace.traceAt (d := d) lay ρ L
    HooksSilent (DialectTrace.Acts d) (TraceState N (unitsOf lay)) d

/-- What a call does at the places of a signature is monotone in the
dialect's traced layer, wherever a run names its memories. -/
def TraceHooksMonotone [TyRefinement d.Ty] :
    Prop :=
  ∀ {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
    (L : RunItems),
    letI := DialectTrace.traceAt (d := d) lay ρ L
    HooksTraceMonotone (DialectTrace.Acts d) (TraceState N (unitsOf lay)) d

variable {d} {N : Type} [DecidableEq N] (lay : N → MemLayout) (ρ : DialectEffects.Mem d → N)
  (L : RunItems)

/-- Hooks that show nothing in the traced layer show nothing in the traced
layer of marked traces. -/
theorem TraceHooksSilent.stepAt (h : TraceHooksSilent d) :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    HooksSilent (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay)) d :=
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have h := h lay ρ L
  letI := DialectTrace.stepAt (d := d) lay ρ L
  ⟨fun as t => (h.resultSlot as t).mapActs, fun as t x => (h.enterArg as t x).mapActs,
    fun as t slot x => (h.leaveResult as t slot x).mapActs⟩

/-- Hooks monotone in the traced layer are monotone in the traced layer of
marked traces. -/
theorem TraceHooksMonotone.stepAt [TyRefinement d.Ty] (h : TraceHooksMonotone d) :
    letI := DialectTrace.stepAt (d := d) lay ρ L
    HooksTraceMonotone (Step (DialectTrace.Acts d)) (TraceState N (unitsOf lay)) d :=
  letI := DialectTrace.traceAt (d := d) lay ρ L
  have h := h lay ρ L
  letI := DialectTrace.stepAt (d := d) lay ρ L
  ⟨fun as t => (h.resultSlot as t).mapActs, fun as t x x' hx => (h.enterArg as t x x' hx).mapActs,
    fun as t slot x x' hx => (h.leaveResult as t slot x x' hx).mapActs⟩

/-- Hooks that do the default in the traced layer show nothing there. -/
theorem TraceHooksSilent.of_default [h : TraceHooksDefault d] : TraceHooksSilent d :=
  fun lay ρ L =>
    letI := DialectTrace.traceAt (d := d) lay ρ L
    HooksSilent.of_default (h.traceAt lay ρ L)

/-- Hooks that do the default in the traced layer are monotone there. -/
theorem TraceHooksMonotone.of_default [TyRefinement d.Ty] [h : TraceHooksDefault d] :
    TraceHooksMonotone d :=
  fun lay ρ L =>
    letI := DialectTrace.traceAt (d := d) lay ρ L
    HooksTraceMonotone.of_default (h.traceAt lay ρ L)

end Koan
