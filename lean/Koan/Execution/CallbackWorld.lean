import Koan.Execution.CallbackTrace
import Koan.Execution.Interpreter
import Koan.Execution.TraceSeen
import Koan.Execution.TraceWorldRefine

/-!
# World responses in a suspended declaration

The same typed response relation admits a final answer or transfers control
to a module function. The world's ordered actions precede the transfer, so
a callback can receive a handle allocated by this very response. Its actual
code executes in the interpreter. Upon return the pending declaration sees
the returned values, the reachable allocations and their units.
-/

namespace Koan.CallbackWorld

variable {d : Dialect} [TyDenote d.Ty] {E A N : Type} {w : N → Nat}

structure Payload (d : Dialect) [TyDenote d.Ty] where
  values : List (DVal d)
  actions : List WorldAct

structure Request (d : Dialect) [TyDenote d.Ty] extends Payload d where
  name : Name

structure Returned (d : Dialect) [TyDenote d.Ty] where
  values : List (DVal d)
  seen : List (List WUnit)

inductive Choice (d : Dialect) [TyDenote d.Ty] where
  | answer (reply : Payload d)
  | callback (request : Request d)

abbrev Phases (d : Dialect) [TyDenote d.Ty] (E A : Type) := CallbackTrace.Phase E A (Request d) (Returned d)

/-- A dialect embeds its calls and final answers into its own event and answer
types. Callback returns belong to the same suspended call in every dialect. -/
structure Surface (d : Dialect) [TyDenote d.Ty] (E A : Type) where
  call : Name → List (DVal d) → List (List WUnit) → E
  answer : Payload d → A

/-- Declarations determine the promise and functions determine their
visibility. The concrete instance reads both from the current module. -/
structure Permissions (d : Dialect) where
  exported : Func d → Bool
  promised : Extern d → Bool

variable [DecidableEq N] [DecidableEq d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty]

/-- At a callback every concrete argument pointer needs a grant from the
world. A poison value contains no pointer. Final answers also permit an
ordinary pointer without provenance. -/
def resolve (names : Nat → N) (s : TraceState N w) (types : List d.Ty)
    (values : List (DVal d)) (callback : Bool) : Option (List (DVal d)) := do
  guard (values.map (·.1) = types)
  guard ((HasPtrs.ptrs values).all fun (n,p) =>
    (!callback || p.prov.isSome) && (s.fromWorldPtr names n p).isSome)
  return HasPtrs.map (s.fromWorldPtr names) values

/-- The state after applying the world's ordered actions, and the typed
program values read through the resulting handle table. -/
def prepare (names : Nat → N) (s : TraceState N w) (types : List d.Ty) (payload : Payload d)
    (callback : Bool) : Option (List (DVal d) × TraceState N w) := do
  let after ← WorldAct.applyAll names payload.actions s
  let vs ← resolve names after types payload.values callback
  return (vs, after)

variable [DialectValidation d]

/-- Functions belong to the current module's symbol table. The world may
reach an exported function by name or an internal function by its previously
escaped function allocation in memory zero. -/
def granted (access : Permissions d) (names : Nat → N) (mod : Module d) (s : TraceState N w)
    (name : Name) (target : Func d) : Bool :=
  access.exported target || (mod.runItems.func? name).any fun a => s.escaped.contains (names 0, a)

/-- The promise comes from the declaration that names this call and accepts
its operand types. The result types the world is asked for do not select
it: the frame of a marked declaration asks only for the results that its
places leave, and none for an `sret` result (#53, Q2 A). -/
def noCallback (access : Permissions d) (mod : Module d) (name : Name) (params : List d.Ty) : Bool :=
  mod.table.externs.any fun e => e.name == name && e.accepts params e.results && access.promised e

structure StepResult (d : Dialect) [TyDenote d.Ty] (E A N : Type) (w : N → Nat) where
  transfer : Except String (CallResponse d)
  act : Phases d E A
  state : TraceState N w

def _root_.Koan.CallBoundary.values : CallBoundary d → List (DVal d)
  | .invoke vs | .returned vs => vs

def event (surface : Surface d E A) (names : Nat → N) (name : Name) (s : TraceState N w)
    (boundary : CallBoundary d) : E ⊕ Returned d :=
  let observed := s.worldVal names boundary.values
  let seen := s.seen names
  match boundary with
  | .invoke _ => .inl (surface.call name observed seen)
  | .returned _ => .inr ⟨observed, seen⟩

/-- One complete exchange phase. A broken promise records the world's
attempt and faults before entering a callback. An ill-typed or inaccessible
response supplies no program path. -/
def step (surface : Surface d E A) (access : Permissions d) (names : Nat → N) (mod : Module d)
    (name : Name) (params results : List d.Ty) (boundary : CallBoundary d) (choice : Choice d)
    (s : TraceState N w) : Except String (StepResult d E A N w) := do
  let before := s.escapeCall names (HasPtrs.ptrs boundary.values)
  let observable := event surface names name before boundary
  match choice with
  | .answer reply =>
    let some (vs, after) := prepare names before results reply false
      | throw (if reply.values.map (·.1) = results then s!"@{name}'s answer uses an unavailable handle or memory action"
          else s!"@{name}'s answer does not have the requested result types")
    return ⟨.ok (.finish vs), ⟨observable, .inl (surface.answer reply)⟩, after⟩
  | .callback req =>
    let some f := mod.func? req.name | throw s!"@{req.name} is not a function in this module"
    let some (vs,after) := prepare names before (f.params.map (·.2)) req.toPayload true
      | throw s!"@{req.name}'s callback has an invalid argument, handle or action"
    if granted access names mod after req.name f then
      let act := ⟨observable, Sum.inr req⟩
      if noCallback access mod name params then
        return ⟨.error s!"external declaration @{name} promised nocallback", act, after⟩
      else return ⟨.ok (.invoke f vs), act, after⟩
    else throw s!"@{req.name} is private and its address has not escaped"

/-- Each admissible choice is one path of the general world. The returned
function, arguments, state and phase are exactly those read by the rule. -/
def respond (surface : Surface d E A) (access : Permissions d) (names : Nat → N) :
    Respond d (TraceM (Phases d E A) (TraceState N w)) := fun mod name params results phase s outcome =>
  ∃ choice r, step surface access names mod name params results phase choice s = .ok r ∧
    outcome = match r.transfer with
      | .ok next => .ok (next, [r.act], r.state)
      | .error reason => .error (reason, [r.act])

end Koan.CallbackWorld
