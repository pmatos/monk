import KoanRef.ScriptStart
import Koan.Execution.CallbackScript

/-!
# Running callbacks on the external-call stack

The machine suspends a declaration while requested Koan code runs in its
own frame. A callback can suspend for another genuine event. Returning
re-enters the original world invocation with the same per-path cursor.
A selected operation, such as a volatile access, answers from that cursor in
its own frame, inside a callback body or outside one.
-/

namespace KoanRef.Machine.Callback

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {N A W ε : Type} {u : N → Nat}

structure Suspended (d : Dialect) [TyDenote d.Ty] where
  frame : Frame d
  callers : List (Wait d)
  params : List d.Ty

inductive Control (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (N ε : Type) (u : N → Nat) where
  | program (cur : Cur d ε (Memories N u)) (callers : List (Wait d))
  | respond (outer : Suspended d) (boundary : CallBoundary d) (fuel : Nat) (mem : Memories N u)

abbrev Response (d : Dialect) [TyDenote d.Ty] (A N W : Type) (u : N → Nat) :=
  Frame d → List d.Ty → CallBoundary d → W → TraceState N u →
    Except String (Except String (CallResponse d) × A × TraceState N u)

def Control.rank : Control d N ε u → Nat × Nat × Nat
  | .program c callers => (1, c.order callers)
  | .respond .. => (0, 0, 0)

variable [DecidableEq N] [DecidableEq d.Ty] [DialectCall d]
  [DialectDenote d (StateT (Memories N u) (ChoiceTree ε))]

def drive (mod : Module d) (handler : Response d A N W u) (control : Control d N ε u)
    (world : WorldCursor A N W) (suspended : List (Suspended d × Nat))
    (ops : OpHandler d A N W u) : ScriptTree d A N W ε u :=
  match control with
  | .program c callers =>
    match _hp : pauseWith ops.select mod (fun vs k mem => (vs,k,mem)) c callers with
    | .external fr args mem stack =>
      drive mod handler (.respond ⟨fr, stack, args.map (·.1)⟩ (.invoke args) fr.n mem) world suspended ops
    | .stopped (.choose w kind k) =>
      .choose w kind fun b => drive mod handler (.program (k b).1 (k b).2) world suspended ops
    | .stopped (.leaf l) =>
      match l with
      | .ub r => .pure (.error (.ub r), world)
      | .noOutcome op => .noOutcome op
      | .ok (.error e) => .pure (.ok (.error e), world)
      | .ok (.ok .fuelExhausted) => .pure (.ok (.ok .fuelExhausted), world)
      | .ok (.ok (.ret (vs,k,mem))) =>
        match suspended with
        | [] => .pure (.ok (.ok (.ret (vs,mem))), world)
        | (outer, budget) :: more =>
          drive mod handler (.respond outer (.returned vs) (min k (budget - 1)) mem) world more ops
    | .operation n f env o os args mem stack selected =>
      match _hr : ops.respond o.op selected args (world.atMem mem) with
      | (.error e, s) => .pure (.error e, .ofState s)
      | (.ok vs, s) => drive mod handler (.program (.den n f env o os (.pure (vs, s.state.mem))) stack)
          (.ofState s) suspended ops
  | .respond outer boundary fuel mem =>
    match _words : world.remaining with
    | [] => .pure (.error (.misfit s!"there is no answer for the call to @{outer.frame.s}"), world)
    | word :: words =>
      match handler outer.frame outer.params boundary word ⟨mem, world.escaped⟩ with
      | .error msg => .pure (.error (.misfit msg), world)
      | .ok (how, act, after) =>
        let next : WorldCursor A N W := ⟨after.escaped, words, act :: world.revActs⟩
        match how with
        | .error msg => .pure (.error (.ub msg), next)
        | .ok (.finish vs) =>
          match outer.frame.resume vs with
          | .error e => .pure (.ok (.error e), next)
          | .ok env => drive mod handler (.program (.ops (min fuel outer.frame.n) outer.frame.f env
              outer.frame.os after.mem) outer.callers) next suspended ops
        | .ok (.invoke target vs) =>
          match target.enter vs with
          | .error e => .pure (.ok (.error e), next)
          | .ok (body, _) =>
            drive mod handler (.program (.slot none fuel target body vs
              ((resultSlots (m := StateT (Memories N u) (ChoiceTree ε)) target.resultAttrsAll
                target.results).run after.mem)) [])
              next ((outer, fuel) :: suspended) ops
termination_by (world.remaining.length, control.rank)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by decide : 0 < 1))
    | apply Prod.Lex.right; apply Prod.Lex.right
      have h := pauseWith_earlier ops.select mod (fun vs k mem => (vs,k,mem)) c callers
      rw [_hp] at h; exact h _
    | apply Prod.Lex.left; change words.length < world.remaining.length; rw [_words]; simp
    | have keeps := ops.keeps o.op selected args (world.atMem mem)
      have h := pauseWith_earlier ops.select mod (fun vs k mem => (vs,k,mem)) c callers
      rw [_hp] at h
      rw [_hr] at keeps
      change s.remaining.length ≤ world.remaining.length at keeps
      apply Prod.lex_def.2
      rcases Nat.lt_or_eq_of_le keeps with lt | eq
      · exact .inl lt
      · exact .inr ⟨eq, Prod.Lex.right _ (Prod.Lex.left _ _ h)⟩

/-- Enter the requested program with an empty callback stack and the supplied
world. Every subsequent call or return inherits this script position. -/
def entry (mod : Module d) (handler : Response d A N W u) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) (s : ScriptState A N W u)
    (ops : OpHandler d A N W u) : ScriptTree d A N W ε u :=
  match f.enter args.toDVals with
  | .error e => .pure (.ok (.error e), .ofState s)
  | .ok (body, _) => drive mod handler (.program (.slot none fuel f body args.toDVals
      ((resultSlots (m := StateT (Memories N u) (ChoiceTree ε)) f.resultAttrsAll f.results).run
        s.state.mem)) []) (.ofState s) [] ops

end KoanRef.Machine.Callback
