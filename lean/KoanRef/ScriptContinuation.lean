import KoanRef.ScriptMachine

namespace KoanRef.Machine

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] {A N W ε α β : Type} {unit : N → Nat}

abbrev ScriptState (A N W : Type) (unit : N → Nat) := Script.State A (TraceState N unit) W
abbrev ScriptMonad (A N W ε : Type) (unit : N → Nat) := Script.M A (TraceState N unit) W ε
abbrev ScriptTree (d : Dialect) [TyDenote d.Ty] (A N W ε : Type) (unit : N → Nat) :=
  ChoiceTree ε (ScriptFinish d A N W unit)

/-- Run a computation in its current state. Only a value continues. Script
misfits, UB and stuckness retain the world's cursor at the point of failure. -/
def scriptAt (x : ExceptT Stuck (ScriptMonad A N W ε unit) α) (s : ScriptState A N W unit)
    (k : α → ScriptState A N W unit → ScriptTree d A N W ε unit) : ScriptTree d A N W ε unit :=
  (x.run.run s).bind fun
    | (.ok (.ok a), t) => k a t
    | (.ok (.error err), t) => .pure (.ok (.error err), .ofState t)
    | (.error err, t) => .pure (.error err, .ofState t)

theorem scriptAt_bind (x : ExceptT Stuck (ScriptMonad A N W ε unit) α)
    (f : α → ExceptT Stuck (ScriptMonad A N W ε unit) β) (s : ScriptState A N W unit)
    (k : β → ScriptState A N W unit → ScriptTree d A N W ε unit) :
    scriptAt (x >>= f) s k = scriptAt x s (fun a t => scriptAt (f a) t k) := by
  unfold scriptAt
  change ((x.run.run s).bind _).bind _ = _
  rw [ChoiceTree.bind_assoc]
  congr 1
  funext p
  rcases p with ⟨(_ | (_ | _)), t⟩ <;> rfl

/-- Follow one ordinary operation tree, turning its UB into the program's
traced UB and preserving the op's no-rule diagnostic. -/
def quietAt (world : WorldCursor A N W) (t : ChoiceTree ε (α × Memories N unit))
    (k : α → ScriptState A N W unit → ScriptTree d A N W ε unit) : ScriptTree d A N W ε unit :=
  match t with
  | .pure (a, mem) => k a (world.atMem mem)
  | .ub r => .pure (.error (.ub r), world)
  | .noOutcome e => .noOutcome e
  | .choose w kd next => .choose w kd fun b => quietAt world (next b) k

theorem scriptAt_liftMem (x : StateT (Memories N unit) (ChoiceTree ε) α)
    (world : WorldCursor A N W) (mem : Memories N unit)
    (k : α → ScriptState A N W unit → ScriptTree d A N W ε unit) :
    scriptAt (ExceptT.lift (Script.liftMem x)) (world.atMem mem) k = quietAt world (x mem) k := by
  unfold scriptAt
  change (((Script.memoryTree (world.atMem mem) (x mem)).bind _).bind _) = _
  rw [ChoiceTree.bind_assoc]
  induction (x mem) with
  | pure p => rcases p with ⟨a, s⟩; rfl
  | ub | noOutcome => rfl
  | choose w kd next ih => exact congrArg (ChoiceTree.choose w kd) (funext ih)

/-- Leaving a Koan stack frame affects only the program's memories. -/
def scriptExit [DecidableEq N] (s : ScriptState A N W unit) : ScriptState A N W unit :=
  { s with state.mem := s.state.mem.exit }

theorem scriptAt_frame [DecidableEq N] (x : ExceptT Stuck (ScriptMonad A N W ε unit) α)
    (s : ScriptState A N W unit) (k : α → ScriptState A N W unit → ScriptTree d A N W ε unit) :
    scriptAt (inFrame x) s k = scriptAt x {s with state.mem := s.state.mem.enter} (fun a t => k a (scriptExit t)) := by
  unfold scriptAt
  change ((_ : ChoiceTree ε _).bind _).bind _ = _
  rw [ChoiceTree.bind_assoc]
  congr 1
  funext p
  rcases p with ⟨(_ | (_ | _)), t⟩ <;> rfl

/-- Leaving a Koan stack frame and entering an empty one, as a tail call
does (ADR-2026-11-09-1553), affects only the program's memories. -/
def scriptTail [DecidableEq N] (s : ScriptState A N W unit) : ScriptState A N W unit :=
  { s with state.mem := s.state.mem.exit.enter }

theorem scriptAt_tail [DecidableEq N] (x : ExceptT Stuck (ScriptMonad A N W ε unit) α)
    (s : ScriptState A N W unit) (k : α → ScriptState A N W unit → ScriptTree d A N W ε unit) :
    scriptAt (inTail x) s k =
      scriptAt x {s with state.mem := s.state.mem.exit.enter} (fun a t => k a (scriptTail t)) := by
  unfold scriptAt
  change ((_ : ChoiceTree ε _).bind _).bind _ = _
  rw [ChoiceTree.bind_assoc]
  congr 1
  funext p
  rcases p with ⟨(_ | (_ | _)), t⟩ <;> rfl

variable [DecidableEq N] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (ScriptMonad A N W ε unit)] [interaction : CallInteraction d (ScriptMonad A N W ε unit)]

namespace Callback

abbrev Bottom (d : Dialect) [TyDenote d.Ty] (A N W ε : Type) (unit : N → Nat) :=
  Result (List (DVal d) × Nat) → ScriptState A N W unit → ScriptTree d A N W ε unit

/-- Returning a function first unwinds its ordinary callers. At the bottom
of this stack the remaining fuel and the exited frame go to the enclosing
callback or the program's observer. -/
def kont (M : Module d) (bottom : Bottom d A N W ε unit) : List (Frame d) → Bottom d A N W ε unit
  | [], r, s => bottom r (scriptExit s)
  | fr :: st, r, s => scriptAt (afterCall M fr.n fr.f fr.env.toEnv fr.o fr.os fr.s r)
      (scriptExit s) (kont M bottom st)

def fuelLeaf (world : WorldCursor A N W) : ScriptTree d A N W ε unit :=
  .pure (.ok (.ok .fuelExhausted), world)

def Bottom.exhausts (b : Bottom d A N W ε unit) : Prop :=
  ∀ s, b .fuelExhausted s = fuelLeaf (.ofState s)

/-- The callers of a tail call's callee first leave the frame it returns
from, so the empty frame it entered in its caller's place makes no
difference to them. -/
theorem kont_scriptTail (M : Module d) (bottom : Bottom d A N W ε unit) (st : List (Frame d))
    (r : Result (List (DVal d) × Nat)) (s : ScriptState A N W unit) :
    kont M bottom st r (scriptTail s) = kont M bottom st r s := by
  cases st <;> rfl

theorem kont_fuel {bottom : Bottom d A N W ε unit} (h : bottom.exhausts) (M : Module d)
    (st : List (Frame d)) (s : ScriptState A N W unit) :
    kont M bottom st .fuelExhausted s = fuelLeaf (.ofState s) := by
  induction st generalizing s with
  | nil => exact h (scriptExit s)
  | cons fr st ih => exact ih (scriptExit s)

def controlSem (M : Module d) (bottom : Bottom d A N W ε unit)
    (world : WorldCursor A N W) (st : List (Frame d)) : Cur d ε (Memories N unit) → ScriptTree d A N W ε unit
  | .ops n f env os S => scriptAt (Func.runOps M n f env.toEnv os) (world.atMem S) (kont M bottom st)
  | .call n f env o os s cargs S => scriptAt (callAt M n f env.toEnv o os s cargs)
      (world.atMem S) (kont M bottom st)
  | .ret vs n S => kont M bottom st (.ret (vs, n)) (world.atMem S)
  | .den n f env o os tree => quietAt world tree fun rs s =>
      scriptAt (afterDenote M n f env.toEnv o os rs) s (kont M bottom st)
  | .ex n f env o args tree => quietAt world tree fun x s =>
      scriptAt (afterExit M n f env.toEnv o args x) s (kont M bottom st)
  | .pk n f env o os args tree => quietAt world tree fun x s =>
      scriptAt (afterPick M n f env.toEnv o os args x) s (kont M bottom st)
  | .tail n f s cargs S => scriptAt (tailAt M n f s cargs) (world.atMem S) (kont M bottom st)
  | .tpk n f cargs tree => quietAt world tree fun x s =>
      scriptAt (afterTailPick M n f cargs x) s (kont M bottom st)

end Callback

/-- The outermost observer receives a returned value and its final memories.
Exhaustion exposes only the world position and recorded acts. -/
def rootBottom : Callback.Bottom d A N W ε unit
  | .ret (vs,_), s => .pure (.ok (.ok (.ret (vs,s.state.mem))), .ofState s)
  | .fuelExhausted, s => Callback.fuelLeaf (.ofState s)

/-- The ordinary callers in a run whose outermost return is observed. -/
abbrev scriptKont (M : Module d) := Callback.kont M (rootBottom (d := d) (A := A) (N := N) (W := W) (ε := ε) (unit := unit))

theorem scriptKont_fuel (M : Module d) (st : List (Frame d)) (s : ScriptState A N W unit) :
    scriptKont (ε := ε) M st .fuelExhausted s = .pure (.ok (.ok .fuelExhausted), .ofState s) :=
  Callback.kont_fuel (fun _ => rfl) M st s

/-- The mathematical continuation of the ordinary machine at the program's outer observer. -/
abbrev Cur.scriptSem (M : Module d) (world : WorldCursor A N W) (st : List (Frame d)) :=
  Callback.controlSem M (rootBottom (ε := ε) (unit := unit)) world st

end KoanRef.Machine
