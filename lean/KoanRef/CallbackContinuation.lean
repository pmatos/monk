import KoanRef.CallbackMachine

namespace KoanRef.Machine.Callback

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N W ε : Type} [DecidableEq N] {unit : N → Nat}
  [sd : DialectDenote d (ScriptMonad A N W ε unit)] [interaction : CallInteraction d (ScriptMonad A N W ε unit)]

/-- A body requested by the world enters and leaves a normal frame. -/
def body (M : Module d) (n : Nat) (target : Func d) (vs : List (DVal d)) : BodyResult d (ScriptMonad A N W ε unit) :=
  Func.callWith (fun g env os => Func.runOps M n g env os) target vs

/-- After the final world reply the external op binds its results and
resumes its own caller using only the fuel that the exchange left. -/
def finish (M : Module d) (fr : Frame d) : Result (List (DVal d) × Nat) → BodyResult d (ScriptMonad A N W ε unit)
  | .fuelExhausted => pure .fuelExhausted
  | .ret (vs,k) => afterExt M (min k fr.n) fr.f fr.env.toEnv fr.o fr.os fr.s vs

def ask (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit)) (outer : Suspended d)
    (fuel : Nat) (phase : CallBoundary d) : BodyResult d (ScriptMonad A N W ε unit) :=
  CallInteraction.exchange (respond M outer.frame.s outer.params outer.results)
    fuel (fun k _ => body M k) fuel (Nat.le_refl _) phase

/-- After the world's final answer `vs` to a call to `@s` with a marked
signature, which asked for the result types `want`, the call gives its
results through its places: the slot's value where a result has a slot and
the world's answer otherwise (`Func.extCallAwait`). -/
def leaveFramed (pads : List (List Attr)) (slots : List (Option (DVal d))) (want : List d.Ty) (s : Name) :
    Result (List (DVal d) × Nat) → BodyResult d (ScriptMonad A N W ε unit)
  | .fuelExhausted => pure .fuelExhausted
  | .ret (vs, k) =>
    if vs.map (·.1) = want then do
      let ws ← ExceptT.lift (leaveResults (m := ScriptMonad A N W ε unit) pads slots (fillSlots slots vs))
      pure (.ret (ws, k))
    else liftExcept (stuck s!"@{s} gives values of types other than its call's result types")

/-- The rest of a run from a suspended invocation, which the world answers
at `phase` with `fuel` left: the exchange, then for a framed call its
results through its places and the frame left, then the caller resumes
below the functions that wait, and `bottom` sees their return. -/
def close (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit)) (outer : Suspended d)
    (fuel : Nat) (phase : CallBoundary d) (s : ScriptState A N W unit) (bottom : Bottom d A N W ε unit) :
    ScriptTree d A N W ε unit :=
  match outer.framing with
  | none => scriptAt (ask M respond outer fuel phase >>= finish M outer.frame) s (kont M bottom outer.callers)
  | some (pads, slots) =>
    scriptAt (ask M respond outer fuel phase >>= leaveFramed pads slots outer.results outer.frame.s) s
      fun r t => scriptAt (finish M outer.frame r) (scriptExit t) (kont M bottom outer.callers)

def suspendedKont (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit)) :
    List (Suspended d × Nat) → Bottom d A N W ε unit
  | [], .fuelExhausted, s => fuelLeaf (.ofState s)
  | [], .ret (vs,_), s => .pure (.ok (.ok (.ret (vs, s.state.mem))), .ofState s)
  | _ :: _, .fuelExhausted, s => fuelLeaf (.ofState s)
  | (outer,budget) :: rest, .ret (vs,k), s =>
    close M respond outer (min k (budget - 1)) (.returned vs) s (suspendedKont M respond rest)

theorem suspended_exhausts (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (stack : List (Suspended d × Nat)) : (suspendedKont M respond stack).exhausts := by
  intro s
  cases stack <;> rfl

end KoanRef.Machine.Callback
