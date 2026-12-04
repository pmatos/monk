import KoanRef.CallbackMachine

namespace KoanRef.Machine.Callback

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {A N W ε : Type} [DecidableEq N] {unit : N → Nat}
  [sd : DialectDenote d (ScriptMonad A N W ε unit)] [interaction : CallInteraction d (ScriptMonad A N W ε unit)]

/-- A body requested by the world enters and leaves a normal frame. -/
def body (M : Module d) (n : Nat) (target : Func d) (vs : List (DVal d)) : BodyResult d (ScriptMonad A N W ε unit) := do
  let (ops, initial) ← liftExcept (target.enter vs)
  inFrame (Func.runOps M n target initial ops)

/-- After the final world reply the external op binds its results and
resumes its own caller using only the fuel that the exchange left. -/
def finish (M : Module d) (fr : Frame d) : Result (List (DVal d) × Nat) → BodyResult d (ScriptMonad A N W ε unit)
  | .fuelExhausted => pure .fuelExhausted
  | .ret (vs,k) => afterExt M (min k fr.n) fr.f fr.env.toEnv fr.o fr.os fr.s vs

def ask (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit)) (outer : Suspended d)
    (fuel : Nat) (phase : CallBoundary d) : BodyResult d (ScriptMonad A N W ε unit) :=
  CallInteraction.exchange (respond M outer.frame.s outer.params (returnTypes outer.frame.o.op))
    fuel (fun k _ => body M k) fuel (Nat.le_refl _) phase

def suspendedKont (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit)) :
    List (Suspended d × Nat) → Bottom d A N W ε unit
  | [], .fuelExhausted, s => fuelLeaf (.ofState s)
  | [], .ret (vs,_), s => .pure (.ok (.ok (.ret (vs, s.state.mem))), .ofState s)
  | _ :: _, .fuelExhausted, s => fuelLeaf (.ofState s)
  | (outer,budget) :: rest, .ret (vs,k), s =>
    scriptAt (ask M respond outer (min k (budget - 1)) (.returned vs) >>= finish M outer.frame)
      s (kont M (suspendedKont M respond rest) outer.callers)

theorem suspended_exhausts (M : Module d) (respond : Koan.Respond d (ScriptMonad A N W ε unit))
    (stack : List (Suspended d × Nat)) : (suspendedKont M respond stack).exhausts := by
  intro s
  cases stack <;> rfl

end KoanRef.Machine.Callback
