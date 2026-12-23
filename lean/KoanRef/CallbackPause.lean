import Koan.Execution.ExternalCallPlaces
import KoanRef.CallbackContinuation

/-!
# A pause of the callback machine, against the reference semantics

The machine of `KoanRef.CallbackMachine` stops at a declaration with the
caller's frame and the call's arguments. What the run does from there is
the spec's `CallInteraction.interactCall` (`externalSem`): an unmarked
declaration asks the world at once; a declaration with a marked signature
makes its results' slots, enters a frame of its own, gives each argument
through its place and asks the world for the results whose slots are none,
as `Func.extCallAwait` says (#53's stage 5). `external_eq` proves that, so
`pause_eq` needs no assumption on the module's declarations.
-/

namespace KoanRef.Machine.Callback

open Koan Memory Bindings

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DecidableEq d.Ty] [DialectCall d]
  {A N W ε : Type} [DecidableEq N] {unit : N → Nat}
  [md : DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]
  [sd : DialectDenote d (ScriptMonad A N W ε unit)]

variable (respond : Koan.Respond d (ScriptMonad A N W ε unit))

/-- The rest of a run from the call of the frame `fr` to a declaration on
the arguments `args`, with the functions `st` waiting, from the memories
`mem`: the world is asked at once for an unmarked declaration, and in the
call's frame, after its slots and its arguments' places, for a marked
one. -/
def externalSem (M : Module d) (bottom : Bottom d A N W ε unit) (world : WorldCursor A N W)
    (fr : Frame d) (args : List (DVal d)) (mem : Memories N unit) (st : List (Wait d)) :
    ScriptTree d A N W ε unit :=
  letI := CallInteraction.ofResponses respond
  match framedExtern? M fr args with
  | none => close M respond ⟨fr, st, args.map (·.1), returnTypes fr.o.op, none⟩ fr.n (.invoke args)
      (world.atMem mem) bottom
  | some e =>
    quietAt world (placeSlots (ε := ε) (resultPads fr e) (returnTypes fr.o.op) mem) fun slots s =>
      quietAt world (placeArgs (ε := ε) (Func.paramAttrsAll e.func) args s.state.mem.enter) fun args' s' =>
        close M respond ⟨fr, st, args.map (·.1), requestedResults (returnTypes fr.o.op) slots,
          some (resultPads fr e, slots)⟩ fr.n (.invoke (hiddenSlots slots ++ args')) (world.atMem s'.state.mem) bottom

/-- A completed ordinary stack hands the callback result and the exact
remaining fuel to its suspended invocation. A declaration pauses that stack.
A selected operation answers in the current frame. -/
def pauseSem {select : d.Op → Bool} (M : Module d) (bottom : Bottom d A N W ε unit) (world : WorldCursor A N W) :
    Pause d ε (Memories N unit) (List (DVal d) × Nat × Memories N unit) select → ScriptTree d A N W ε unit :=
  letI := CallInteraction.ofResponses respond
  pauseAt M bottom world (fun (vs,k,mem) => bottom (.ret (vs,k)) (world.atMem mem))
    (externalSem respond M bottom world)

set_option maxHeartbeats 1200000 in
/-- The machine's rule at a declaration is the spec's call, through the
frame of a declaration with a marked signature. -/
theorem external_eq {select : d.Op → Bool}
    (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) select)
    (M : Module d) (bottom : Bottom d A N W ε unit) (world : WorldCursor A N W)
    (n : Nat) (f : Func d) (env : Bindings d) (o : Operation d) (os : List (Operation d)) (name : Name)
    {ts : List d.Ty} (args : HVector toType ts) (mem : Memories N unit) (st : List (Wait d))
    (hg : M.func? name = none) (hd : M.declares name ts (returnTypes o.op) = true) :
    letI := CallInteraction.ofResponses respond
    externalSem respond M bottom world ⟨n,f,env,o,os,name⟩ args.toDVals mem st =
      scriptAt (callAt M n f env.toEnv o os name args) (world.atMem mem) (kont M bottom st) := by
  letI := CallInteraction.ofResponses respond
  simp only [callAt, hg, hd, ite_true]
  unfold CallInteraction.interactCall externalSem framedExtern?
  simp only [HVector.toDVals_types]
  cases he : M.externAt? name ts (returnTypes o.op) (siteAttrs o.op) with
  | none => rfl
  | some e =>
    have hname := Module.externAt?_name he
    cases hm : e.marked with
    | false =>
      simp only [hm, Bool.false_eq_true, ite_false, Func.extCallAwait_unmarked (m := ScriptMonad A N W ε unit) hm,
        hname]
      rfl
    | true =>
      simp only [ite_true, Func.extCallAwait, hm, hname]
      dsimp only [CallInteraction.ofResponses]
      rw [scriptAt_bind, scriptAt_bind, (quiet.resultSlots _ _).at_]
      refine quietAt_congr _ _ fun slots m₁ => ?_
      rw [scriptAt_frame, scriptAt_bind, (quiet.enterArgs _ _).at_]
      refine quietAt_congr _ _ fun args' m₂ => ?_
      simp only [close, ask, scriptAt_bind]
      rfl

set_option maxHeartbeats 1200000 in
/-- Advancing through ordinary Koan instructions to the next choice,
declaration or return preserves the whole scripted computation. -/
theorem pause_eq {select : d.Op → Bool}
    (quiet : QuietRules (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit) select)
    (M : Module d) (bottom : Bottom d A N W ε unit) (h : bottom.exhausts)
    (c : Cur d ε (Memories N unit)) (st : List (Wait d)) (world : WorldCursor A N W) :
    letI := CallInteraction.ofResponses respond
    pauseSem respond M bottom world (pauseWith select M (fun vs k mem => (vs,k,mem)) c st) =
      controlSem M bottom world st c := by
  letI := CallInteraction.ofResponses respond
  apply pauseAt_eq quiet M bottom h world _ _ _ (fun _ _ _ => rfl)
  intro n f env o os name ts args mem st hg hd
  exact external_eq respond quiet M bottom world n f env o os name args mem st hg hd

end KoanRef.Machine.Callback
