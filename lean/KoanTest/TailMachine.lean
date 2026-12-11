import KoanTest.TailDialect
import KoanRef.MachineModes
import KoanRef.MachineSpace

/-!
`koan-ref`'s machine on the tail-call dialect of `KoanTest.TailDialect`
(#54): the machine's runs end as the spec's interpreter ends them, and a
chain of tail calls keeps the stack of waiting callers empty, as the space
promise says (ADR-2026-11-09-1553), where the same recursion by `call` and
`ret` grows it by one caller a level.
-/

namespace KoanTest.Tail

open Koan Memory KoanRef

/-- How the machine's one path of a run ends, for the checks below. -/
def leafOutcome : Option (List (Machine.Leaf TailDialect Empty × Nat)) → String
  | some [(.ok (.ok (.ret [⟨.inl (.int 8), .value v⟩])), _)] => s!"ret {v.toNat}"
  | some [(.ok (.ok .fuelExhausted), _)] => "fuel"
  | some [(.ok (.error _), _)] => "stuck"
  | some [(.ub _, _)] => "ub"
  | _ => "other"

/-- The machine's run of the one-parameter function `f` on `%x = x`, with
`fuel` steps, from the empty memories. -/
def machine1 (f : Func TailDialect) (x : BitVec 8) (fuel : Nat) : String :=
  match arg1 f x with
  | some args =>
    leafOutcome (Machine.exhaustive (ε := Empty) (N := Unit) (unit := fun _ => 0) tailModule
      Memories.empty f args fuel 16)
  | none => "other"

-- The machine and the spec's interpreter agree on each of these runs.
#guard [count, deep, towide, tonone, toext].all fun f => [0, 1, 5].all fun x =>
  [3, 7, 16, 17, 100].all fun n => machine1 f x n == run1 f x n
#guard machine1 count 100 1000 == "ret 0"
#guard machine1 count 100 302 == "ret 0"
#guard machine1 count 100 301 == "fuel"

/-- The machine's run of `@sel` on the selector `t` and `%x = 4`, with
`fuel` steps, from the empty memories. -/
def machineSel (t : PoisonOr (BitVec 8)) (fuel : Nat := 100) : String :=
  leafOutcome (Machine.exhaustive (ε := Empty) (N := Unit) (unit := fun _ => 0) tailModule
    Memories.empty sel (.cons t (.cons (.value 4) .nil)) fuel 16)

-- A tail call whose callee is picked: the machine and the interpreter agree
-- on each selector, poison included, and on the fuel that the pick and the
-- call take.
#guard [PoisonOr.poison, .value 0, .value 1, .value 2, .value 3, .value 4].all fun t =>
  [1, 15, 16, 100].all fun n => machineSel t n == runSel t n

/-- The number of callers that wait at each choice of the machine's run
from the state `p`, at most `k` of them, where each choice goes on with
the bit `0`. -/
def waiting (p : Machine.Cur TailDialect Empty (Memories Unit fun _ => 0) × List (Machine.Frame TailDialect)) :
    Nat → List Nat
  | 0 => []
  | k + 1 => match Machine.advance tailModule (fun vs _ => vs) p.1 p.2 with
    | .leaf _ => []
    | .choose _ _ next => (next 0).2.length :: waiting (next 0) k

/-- The callers that wait at each choice of the run of the one-parameter
function `f` on `%x = x`. -/
def waitingOf (f : Func TailDialect) (x : BitVec 8) : List Nat :=
  match f.enter [⟨int 8, (.value x : toType (int 8))⟩] with
  | .ok (body, env) => waiting (.ops 10000 f (Bindings.ofEnv env) body Memories.empty.enter, []) 300
  | .error _ => []

-- A chain of tail calls has no caller waiting at any of its 100 choices.
#guard waitingOf countf 100 == List.replicate 100 0
-- The same recursion by `call` and `ret` has one more caller waiting at
-- each level.
#guard waitingOf deepf 100 == List.range 100
-- Under one call that is not a tail call, the chain of tail calls keeps
-- that one caller waiting, and no more, at each of its 100 choices.
#guard waitingOf outer 100 == List.replicate 100 1

/-- The frame depth of the memories, `Memories.frames`, that the machine's
state `c` holds after a choice. -/
def depthAt : Machine.Cur TailDialect Empty (Memories Unit fun _ => 0) → Option Nat
  | .den _ _ _ _ _ (.pure (_, S)) => some S.frames.length
  | .ops _ _ _ _ S => some S.frames.length
  | _ => none

/-- The frame depth at each choice of the machine's run from the state `p`,
at most `k` of them, where each choice goes on with the bit `0`. -/
def depths (p : Machine.Cur TailDialect Empty (Memories Unit fun _ => 0) × List (Machine.Frame TailDialect)) :
    Nat → List (Option Nat)
  | 0 => []
  | k + 1 => match Machine.advance tailModule (fun vs _ => vs) p.1 p.2 with
    | .leaf _ => []
    | .choose _ _ next => depthAt (next 0).1 :: depths (next 0) k

/-- The frame depth at each choice of the run of the one-parameter function
`f` on `%x = x`. -/
def depthsOf (f : Func TailDialect) (x : BitVec 8) : List (Option Nat) :=
  match f.enter [⟨int 8, (.value x : toType (int 8))⟩] with
  | .ok (body, env) => depths (.ops 10000 f (Bindings.ofEnv env) body Memories.empty.enter, []) 300
  | .error _ => []

-- A chain of tail calls leaves the caller's frame before it enters the
-- callee's, so the memories keep one frame at each of its 100 choices.
#guard depthsOf countf 100 == List.replicate 100 (some 1)
-- The same recursion by `call` and `ret` enters one more frame a level.
#guard depthsOf deepf 100 == (List.range 100).map fun i => some (i + 1)

/-- Every call of every function of the module but `@deep` and `@deepf`
is a tail call. -/
def tailOnly : Module TailDialect :=
  { items := [.func count, .func countf, .func wide, .func towide, .func tonone, .extern ext,
      .func sel], locs := [(0, .unknown)] }

theorem tailOnly_tailCallsOnly : Machine.Module.TailCallsOnly tailOnly := by
  unfold Machine.Module.TailCallsOnly Machine.Func.TailCallsOnly
  decide

/-- The space promise on this module: no state that the machine reaches
from the start of a run of `@countf` has a caller that waits, whatever the
fuel and whatever it chooses. -/
theorem countf_noCaller {x : BitVec 8} {body : List (Operation TailDialect)} {env : Env TailDialect}
    (hen : countf.enter [⟨int 8, (.value x : toType (int 8))⟩] = .ok (body, env)) (fuel : Nat)
    {q : Machine.Cur TailDialect Empty (Memories Unit fun _ => 0) × List (Machine.Frame TailDialect)}
    (h : Machine.Reaches tailOnly (fun vs _ => vs)
      (.ops fuel countf (Bindings.ofEnv env) body Memories.empty.enter, []) q) :
    q.2 = [] :=
  (Machine.reaches_noCaller tailOnly_tailCallsOnly
    (Machine.start_tailOnly tailOnly_tailCallsOnly (by simp [tailOnly, Module.funcs, List.filterMap, Item.func?]) hen fuel _) h).1

/-- In `tailModule`, `@countf`'s tail call to itself runs the callee with
the callers that wait as they were, whichever callers wait, `@outer`'s
among them. -/
theorem countf_tailKeeps {n : Nat} {cargs : HVector toType [int 8]} {body : List (Operation TailDialect)}
    {genv : Bindings TailDialect} {S : Memories Unit fun _ => 0} {st : List (Machine.Frame TailDialect)}
    (he : Bindings.enter countf cargs = .ok (body, genv)) :
    Machine.pauseWith (ε := Empty) (fun _ => false) tailModule (fun vs _ _ => vs)
        (.tail n countf "countf" cargs S) st =
      Machine.pauseWith (fun _ => false) tailModule (fun vs _ _ => vs)
        (.ops n countf genv body S.exit.enter) st :=
  Machine.pauseWith_tail (by rfl) rfl he

end KoanTest.Tail
