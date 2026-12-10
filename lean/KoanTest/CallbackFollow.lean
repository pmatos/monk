import Koan.Execution.CallbackFollow
import KoanTest.TraceDialect

/-!
Tests of the one-step following of a frame's moves
(`Koan.Execution.CallbackFollow`), on the emit dialect of
`KoanTest.TraceDialect`: a guarded pair of frames with no ops left is a
followed pair, and no frame is ever followed by a waiting declaration.
-/

namespace KoanTest.CallbackFollow

open Koan Koan.Memory Koan.CallInteraction Koan.CallbackWorld
open KoanTest.TraceDialect

/-- The gate that relates every pair of phases and states. -/
def freeGate : PhasesAt EmitDialect Unit (unitsOf lay) := fun _ _ _ _ _ _ _ => True

/-- An operation of the emit dialect, to name a declaration's call. -/
def call : Operation EmitDialect :=
  { results := [], op := .emit, operands := [], succs := [], regions := [], loc := 0 }

/-- A frame with no ops left, on the same state, is a followed pair: the
guard holds, and the frame runs no op whose rule it would need. -/
example [DialectDenote EmitDialect
    (TraceM (Step (Acts EmitDialect)) (TraceState Unit (unitsOf lay)))] : CCfg.Follows (A := Acts EmitDialect) (fun _ _ => True) freeGate
    (.run emitMain [] [] inCall) (.run emitMain [] [] inCall) :=
  ⟨.run ⟨rfl, rfl, trivial, TraceState.isRefinedBy_refl _⟩ trivial,
    fun hc o hmem _ => by
    cases hc
    exact (List.not_mem_nil hmem).elim⟩

/-- A frame is never followed by a waiting declaration. -/
example [DialectDenote EmitDialect
    (TraceM (Step (Acts EmitDialect)) (TraceState Unit (unitsOf lay)))]
    (h : CCfg.Follows (A := Acts EmitDialect) (fun _ _ => True) freeGate
    (.run emitMain [] emitOps inCall)
    (.wait emitMain [] call [] "@sort" [] (.invoke []) inCall)) : False := by
  cases h.guarded

end KoanTest.CallbackFollow
