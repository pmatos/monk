import Koan.Core.Trace
import Koan.Execution.CallbackRefine
import Koan.Execution.CallbackFinite

/-!
# Fixed callback worlds for the core dialect

The core event records the declared symbol, typed projected arguments and visible memory. Its final answer retains the values and ordered actions of the chosen payload. At a fixed world sequence the core instruction rules and the callback protocol therefore have finite branching.
-/

namespace Koan.Core.Callback

open Memory

def surface : CallbackWorld.Surface CoreDialect (DialectTrace.Event CoreDialect) (DialectTrace.Answer CoreDialect) where
  call := .call
  answer p := (p.values,p.actions)

theorem surface_monotone : surface.Monotone := fun _ _ _ _ _ vs seen => ⟨rfl,vs,seen⟩

theorem answer_injective (x y : CallbackWorld.Payload CoreDialect) (h : surface.answer x = surface.answer y) : x=y := by
  cases x; cases y; cases h; rfl

variable {N : Type} [DecidableEq N] (lay : N → MemLayout) (names : Nat → N) (items : RunItems)
  (access : CallbackWorld.Permissions CoreDialect)

/-- The core's actual rules and callback protocol have finitely many
successful outcomes for each fixed stream of world responses. -/
theorem finite :
    letI := CallbackWorld.markedOps (d := CoreDialect) lay names items
    CallInteraction.Finite (d := CoreDialect) (CallbackWorld.markedResponse (d := CoreDialect) lay names surface access) := by
  exact CallbackWorld.finite_rules (d := CoreDialect) lay names names items surface access TraceHooksFinite.of_default answer_injective (opsTraceFinite lay names items)

end Koan.Core.Callback
