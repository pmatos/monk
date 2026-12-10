import Koan.Execution.CallbackGuard
import KoanTest.TraceDialect

/-!
Tests of the guard on pairs of configurations of a run with callbacks
(`Koan.Execution.CallbackGuard`), on the emit dialect of
`KoanTest.TraceDialect`: equal frames are guarded, a suspended declaration
is guarded at a phase that the gate relates, a frame and a waiting
declaration are never guarded, an entry starts a guarded pair, and equal
configurations are guarded in a module compared with itself.
-/

namespace KoanTest.CallbackGuard

open Koan Koan.Memory Koan.CallInteraction Koan.CallbackWorld
open KoanTest.TraceDialect

/-- The gate that relates every pair of phases and states. -/
def freeGate : PhasesAt EmitDialect Unit (unitsOf lay) := fun _ _ _ _ _ _ _ => True

/-- The gate of a module compared with itself: the same phase and state. -/
def sameGate' : PhasesAt EmitDialect Unit (unitsOf lay) :=
  fun _ _ _ phase s phase' s' => phase = phase' ∧ s = s'

/-- An operation of the emit dialect, to name a declaration's call. -/
def call : Operation EmitDialect :=
  { results := [], op := .emit, operands := [], succs := [], regions := [], loc := 0 }

/-- Equal frames of one function are guarded: the frame relation holds and
the matched relation relates a configuration to itself. -/
example : CCfg.Guard (fun _ _ => True) freeGate (.run emitMain [] emitOps inCall)
    (.run emitMain [] emitOps inCall) :=
  .run ⟨rfl, rfl, trivial, TraceState.isRefinedBy_refl _⟩ trivial

/-- A suspended call of a declaration is guarded by a gate that holds at the
phase. -/
example : CCfg.Guard (fun _ _ => True) freeGate
    (.wait emitMain [] call [] "@sort" [] (.invoke []) inCall)
    (.wait emitMain [] call [] "@sort" [] (.invoke []) inCall) :=
  .wait rfl trivial rfl rfl rfl rfl trivial

/-- A frame and a waiting declaration are never a guarded pair. -/
example (h : CCfg.Guard (fun _ _ => True) freeGate (.run emitMain [] emitOps inCall)
    (.wait emitMain [] call [] "@sort" [] (.invoke []) inCall)) : False := by
  cases h

/-- An entry under a condition that holds starts a guarded pair of frames. -/
example (h : emitMain.enter [] = .ok (emitOps, [])) :
    CCfg.Guard (fun _ _ => True) freeGate
      (.run emitMain [] emitOps { inCall with mem := inCall.mem.enter })
      (.run emitMain [] emitOps { inCall with mem := inCall.mem.enter }) :=
  CCfg.Guard.entry (g := emitMain) (vs := []) (vs' := []) (s := inCall) (t := inCall)
    (body := emitOps) (env := []) (env' := []) (fun _ _ _ _ _ => trivial) trivial
    (TraceState.isRefinedBy_refl _) h h

/-- Equal configurations are guarded in a module compared with itself. -/
example : CCfg.Guard (fun (c c' : TCfg EmitDialect Unit (unitsOf lay)) => c = c') sameGate'
    (.wait emitMain [] call [] "@sort" [] (.invoke []) inCall)
    (.wait emitMain [] call [] "@sort" [] (.invoke []) inCall) :=
  CCfg.Guard.eq (fun _ => Core.Ty.isRefinedBy_refl _) (fun _ _ _ _ _ => ⟨rfl, rfl⟩) _

/-- A guarded pair is matched. -/
example : CCfg.Matched freeGate (.run emitMain [] emitOps inCall)
    (.run emitMain [] emitOps inCall) :=
  CCfg.Guard.matched (G := fun _ _ => True) (gate := freeGate)
    (.run ⟨rfl, rfl, trivial, TraceState.isRefinedBy_refl _⟩ trivial)

end KoanTest.CallbackGuard
