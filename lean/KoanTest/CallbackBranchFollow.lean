import Koan.Execution.CallbackFollowBranch
import KoanTest.TraceDialect

/-!
Tests of the branch of a callback run and its call origins
(`Koan.Execution.CallbackFollowBranch`), on the emit dialect of
`KoanTest.TraceDialect`: a pair of frames starts with no origin, and a
waiting pair keeps the origin it was given across a response.
-/

namespace KoanTest.CallbackBranchFollow

open Koan Koan.Memory Koan.CallInteraction Koan.CallbackWorld
open KoanTest.TraceDialect

/-- The gate that relates every pair of phases and states. -/
def freeGate : PhasesAt EmitDialect Unit (unitsOf lay) := fun _ _ _ _ _ _ _ => True

/-- An operation of the emit dialect, to name a declaration's call. -/
def call : Operation EmitDialect :=
  { results := [], op := .emit, operands := [], succs := [], regions := [], loc := 0 }

/-- A module with no functions, for the branch's two sides. -/
def emptyModule : Module EmitDialect := ⟨[], [], [], [], none⟩

/-- A pair of frames starts with no origin: it is a branch whose origin
field is vacuous. -/
example [DialectDenote EmitDialect
    (TraceM (Step (Acts EmitDialect)) (TraceState Unit (unitsOf lay)))]
    {respond : Respond EmitDialect (TraceM (Step (Acts EmitDialect)) (TraceState Unit (unitsOf lay)))} :
    CCfg.Branch (respond := respond) emptyModule emptyModule (fun _ _ => True) freeGate
      0 0 0 0 (.run emitMain [] [] inCall) (.run emitMain [] [] inCall) :=
  CCfg.Branch.run (respond := respond) ⟨.run ⟨rfl, rfl, trivial, TraceState.isRefinedBy_refl _⟩ trivial,
    fun hc o hmem _ => by
    cases hc
    exact (List.not_mem_nil hmem).elim⟩

/-- A waiting pair keeps its origin across a response: the branch of the
resumed pair is the branch of the waiting pair with the new guard. -/
example [DialectDenote EmitDialect
    (TraceM (Step (Acts EmitDialect)) (TraceState Unit (unitsOf lay)))]
    {respond : Respond EmitDialect (TraceM (Step (Acts EmitDialect)) (TraceState Unit (unitsOf lay)))}
    {G : Guarded EmitDialect Unit (unitsOf lay)}
    {gate : PhasesAt EmitDialect Unit (unitsOf lay)}
    (hb : CCfg.Branch (respond := respond) emptyModule emptyModule G gate 0 0 0 0
      (.wait emitMain [] call [] "@sort" [] (.invoke []) inCall)
      (.wait emitMain [] call [] "@sort" [] (.invoke []) inCall))
    (hnew : CCfg.Origin (respond := respond) emptyModule emptyModule G 0 0 0 0
      emitMain [] [] call [] "@sort" [] (.returned []) inCall (.returned []) inCall)
    (hg : CCfg.Guard G gate
      (.wait emitMain [] call [] "@sort" [] (.returned []) inCall)
      (.wait emitMain [] call [] "@sort" [] (.returned []) inCall)) :
    CCfg.Branch (respond := respond) emptyModule emptyModule G gate 0 0 0 0
      (.wait emitMain [] call [] "@sort" [] (.returned []) inCall)
      (.wait emitMain [] call [] "@sort" [] (.returned []) inCall) :=
  CCfg.Branch.back (k := 0) (k' := 0) hb hnew hg

end KoanTest.CallbackBranchFollow
