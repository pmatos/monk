import Koan.Execution.ExternalCallPlaces
import KoanRef.CallbackContinuation

namespace KoanRef.Machine.Callback

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
  {A N W ε : Type} [DecidableEq N] {unit : N → Nat}
  [md : DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]
  [sd : DialectDenote d (ScriptMonad A N W ε unit)]

variable (respond : Koan.Respond d (ScriptMonad A N W ε unit))


/-- A completed ordinary stack hands the callback result and the exact
remaining fuel to its suspended invocation. A declaration pauses that stack.
A selected operation answers in the current frame. -/
def pauseSem {select : d.Op → Bool} (M : Module d) (bottom : Bottom d A N W ε unit) (world : WorldCursor A N W) :
    Pause d ε (Memories N unit) (List (DVal d) × Nat × Memories N unit) select → ScriptTree d A N W ε unit :=
  letI := CallInteraction.ofResponses respond
  pauseAt M bottom world (fun (vs,k,mem) => bottom (.ret (vs,k)) (world.atMem mem))
    (fun fr args mem st => scriptAt (ask M respond ⟨fr,st,args.map (·.1)⟩ fr.n (.invoke args) >>= finish M fr)
      (world.atMem mem) (kont M bottom st))

set_option maxHeartbeats 1200000 in
/-- Advancing through ordinary Koan instructions to the next choice,
declaration or return preserves the whole scripted computation. -/
theorem pause_eq [HooksDefault d (ScriptMonad A N W ε unit)] {select : d.Op → Bool}
    (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) select)
    (M : Module d) (hU : M.Unmarked) (bottom : Bottom d A N W ε unit) (h : bottom.exhausts)
    (c : Cur d ε (Memories N unit)) (st : List (Frame d)) (world : WorldCursor A N W) :
    letI := CallInteraction.ofResponses respond
    pauseSem respond M bottom world (pauseWith select M (fun vs k mem => (vs,k,mem)) c st) =
      controlSem M bottom world st c := by
  letI := CallInteraction.ofResponses respond
  apply pauseAt_eq quiet M bottom h world _ _ _ (fun _ _ _ => rfl)
  intro n f env o os name ts args mem st hg hd
  simp only [callAt, hg, hd, ite_true, HVector.toDVals_types,
    CallInteraction.interactCall_unmarked (m := ScriptMonad A N W ε unit) hU]
  rfl

end KoanRef.Machine.Callback
