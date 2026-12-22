import KoanRef.PauseRank
import Koan.Execution.ScriptTreeRuns

namespace KoanRef.Machine

open Koan Memory

/-- The state of the world while ordinary instructions run. The machine
keeps the current memories itself, so crossing a call boundary never
retains an obsolete set of memories. -/
structure WorldCursor (A N W : Type) where
  escaped : List (N × AllocId)
  remaining : List W
  revActs : List A

variable {A N W ε : Type} {unit : N → Nat}

def WorldCursor.atMem (c : WorldCursor A N W) (mem : Memories N unit) :
    Script.State A (TraceState N unit) W := ⟨⟨mem, c.escaped⟩, c.remaining, c.revActs⟩

def WorldCursor.ofState (s : Script.State A (TraceState N unit) W) : WorldCursor A N W :=
  ⟨s.state.escaped, s.remaining, s.revActs⟩

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d]
  [DecidableEq N] [DecidableEq d.Ty] [DialectCall d]
  [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]

/-- A finished program path keeps its actual memories at return. Earlier
UB, a stuck instruction and exhausted fuel each keep the world's trace and
script position. -/
abbrev ScriptFinish (d : Dialect) [TyDenote d.Ty] (A N W : Type) (unit : N → Nat) :=
  Except Script.Fault (Except Stuck (Result (List (DVal d) × Memories N unit))) × WorldCursor A N W

abbrev Respond (d : Dialect) [TyDenote d.Ty] (A N W : Type) (unit : N → Nat) :=
  Name → List (DVal d) → List d.Ty → Script.State A (TraceState N unit) W →
    Except Script.Fault (List (DVal d)) × Script.State A (TraceState N unit) W

/-- The selected non-calling operations that need the current world. Their
typed values and updated cursor resume the same instruction's continuation.
A response consumes answers and never lengthens the script. -/
structure OpHandler (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (A N W : Type) (unit : N → Nat) where
  select : d.Op → Bool
  respond : (op : d.Op) → select op = true → HVector toType (sig op) →
    Script.State A (TraceState N unit) W →
    Except Script.Fault (HVector toType (returnTypes op)) × Script.State A (TraceState N unit) W
  keeps : ∀ op h args s, (respond op h args s).2.remaining.length ≤ s.remaining.length

/-- All operations follow their ordinary memory rules in this configuration. -/
def OpHandler.none : OpHandler d A N W unit :=
  ⟨fun _ => false, (fun _ h => nomatch h), fun _ h => nomatch h⟩

/-- Resume the caller at the instruction after the external declaration.
The same arity/type and SSA binding checks apply to external responses as
to the generic interpreter's `afterExt`. -/
def Frame.resume (fr : Frame d) (vs : List (DVal d)) : Except Stuck (Bindings d) :=
  if vs.map (·.1) = returnTypes fr.o.op then
    fr.env.bind fr.o.results vs "an op names a number of results other than it gives"
  else stuck s!"@{fr.s} gives values of types other than its call's result types"

set_option wf.preprocess false in
/-- Run ordinary instructions with the existing machine. At a declaration
apply one world response and continue with the same stack. Choices retain
the entire cursor independently on every branch. -/
def scriptDrive (M : Module d) (respond : Respond d A N W unit)
    (c : Cur d ε (Memories N unit)) (st : List (Wait d)) (world : WorldCursor A N W)
    (ops : OpHandler d A N W unit := .none) :
    ChoiceTree ε (ScriptFinish d A N W unit) :=
  match _hp : pauseWith ops.select M (fun vs _ S => (vs, S)) c st with
  | .stopped (.leaf l) => match l with
    | .ub r => .pure (.error (.ub r), world)
    | .noOutcome e => .noOutcome e
    | .ok r => .pure (.ok r, world)
  | .stopped (.choose width kind k) =>
    .choose width kind fun b => scriptDrive M respond (k b).1 (k b).2 world ops
  | .external fr args S stack =>
    let (result, s) := respond fr.s args (returnTypes fr.o.op) (world.atMem S)
    match result with
    | .error e => .pure (.error e, .ofState s)
    | .ok vs => match fr.resume vs with
      | .error e => .pure (.ok (.error e), .ofState s)
      | .ok env => scriptDrive M respond (.ops fr.n fr.f env fr.os s.state.mem) stack (.ofState s) ops
  | .operation n f env o os args S stack selected =>
    let (result, s) := ops.respond o.op selected args (world.atMem S)
    match result with
    | .error e => .pure (.error e, .ofState s)
    | .ok vs => scriptDrive M respond (.den n f env o os (.pure (vs, s.state.mem))) stack (.ofState s) ops
termination_by c.order st
decreasing_by
  · have h := pauseWith_earlier ops.select M (fun vs _ S => (vs, S)) c st
    rw [_hp] at h
    exact h b
  · have h := pauseWith_earlier ops.select M (fun vs _ S => (vs, S)) c st
    rw [_hp] at h
    exact Prod.Lex.left _ _ h

  · have h := pauseWith_earlier ops.select M (fun vs _ S => (vs, S)) c st
    rw [_hp] at h
    exact Prod.Lex.left _ _ h

/-- Each program UB is a tracked result with the current world cursor. -/
theorem scriptDrive_tracksUB (M : Module d) (respond : Respond d A N W unit)
    (c : Cur d ε (Memories N unit)) (st : List (Wait d)) (world : WorldCursor A N W) (reason : String)
    (ops : OpHandler d A N W unit := .none) :
    ¬ (scriptDrive M respond c st world ops).toSet (.ub reason) := by
  fun_induction scriptDrive M respond c st world ops <;> simp_all [ChoiceTree.toSet]

end KoanRef.Machine
