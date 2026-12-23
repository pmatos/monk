import Koan.Execution.CallPlaces

/-!
# The frame of a marked external call, at the world

An external call may name a declaration whose signature carries attributes,
as an aggregate that passes by value does (`byval`, ADR-2026-11-09-1550).
The call hooks of #53 give such a place its meaning. Stage 3c-3 gives a
call to such a declaration a frame of its own when a world answers it, as
the human ruled on 2026-12-05, on #53 (Q2 A):

* The slots of the results are made first, in the caller's frame.
* Inside the call's frame, each argument becomes what the callee receives at
  its parameter, by `enterArg`. The world is handed the results' slots
  first, as C passes its hidden pointer first, and then those arguments
  (`hiddenSlots`), and it is asked for the result types that the places
  leave: every result whose slot is none.
* When the world answers, the call's results are given by `leaveResult` for
  each result, whose value is its slot's where it has one and the world's
  answer otherwise.

An unmarked declaration runs exactly as it did before the hooks: no slot, no
frame, and the world's rule on the call's arguments and result types. The
branch on the declaration's marked signature (`Extern.marked`) is made by
`CallInteraction.interactCall`, which the interpreter's interactive dispatch
calls: so an ordinary interactive run frames a marked declaration, and an
unmarked one keeps the world's rule.

None of this takes a step of fuel. A marked external call's slot and copies
escape to the world in that order, as #51's escape rules say for the values
a call hands it, so the world fills an `sret` result by its actions on the
slot (Q2 A). The frame frees the copies when the call returns; the slot is
the caller's. The layers with no world keep the external call UB:
the core's traced rule and its frames come with stage 4 of #53.
-/

namespace Koan

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] {m : Type → Type}
  [Monad m] [MonadFrame m] [DialectDenote d m]

/-- The result types that an external call asks the world for, given its
results' slots: every result whose slot is none, in order. A result whose
slot is a memory is filled through the slot, so the world gives no value for
it. -/
def requestedResults : List d.Ty → List (Option (DVal d)) → List d.Ty
  | t :: ts, none :: slots => t :: requestedResults ts slots
  | _ :: ts, some _ :: slots => requestedResults ts slots
  | t :: ts, [] => t :: requestedResults ts []
  | [], _ => []

/-- The slots that a marked external call hands the world ahead of its
arguments: every result's slot that is a memory, in order. The world sees
each as a pointer argument, so the slot escapes to it before the arguments
do, as C passes its hidden pointer first (#53, Q2 A). -/
def hiddenSlots : List (Option (DVal d)) → List (DVal d) :=
  List.filterMap id

/-- The values that a call's results are given before the places act: the
slot's value for a result that has a slot, since the call's result is that
memory, and the world's answer for a result that has none. -/
def fillSlots : List (Option (DVal d)) → List (DVal d) → List (DVal d)
  | some s :: slots, vs => s :: fillSlots slots vs
  | none :: slots, v :: vs => v :: fillSlots slots vs
  | _ :: slots, [] => fillSlots slots []
  | [], _ => []

/-- What an external call of the declaration `e` does when a world may call
back into the module: its results' slots, then, in the call's frame, the
arguments that the declaration receives, the world's answer, given the slots
and then those arguments, for the results whose slots are none, and the
call's results. The world keeps the fuel that
the call leaves. An unmarked declaration is the world's rule itself. -/
def Func.extCallAwait (M : Module d)
    (apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty →
      (fuel : Nat) → ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m) →
      BodyResult d m)
    (e : Extern d) (rs ts : List d.Ty) (args : List (DVal d)) (n : Nat)
    (enter : (k : Nat) → k ≤ n → Func d → List (DVal d) → BodyResult d m) :
    BodyResult d m :=
  if e.marked then do
    let slots ← ExceptT.lift
      (resultSlots (m := m) (padAttrs rs.length e.resultAttrs) rs)
    inFrame do
      let args' ← ExceptT.lift (enterArgs (m := m) (Func.paramAttrsAll e.func) args)
      let want := requestedResults rs slots
      match ← apply M e.name ts (hiddenSlots slots ++ args') want n enter with
      | .fuelExhausted => pure .fuelExhausted
      | .ret (vs, k) =>
        if vs.map (·.1) = want then do
          let ws ← ExceptT.lift (leaveResults (m := m) (padAttrs rs.length e.resultAttrs) slots
            (fillSlots slots vs))
          pure (.ret (ws, k))
        else liftExcept (stuck s!"@{e.name} gives values of types other than its call's result types")
  else apply M e.name ts args rs n enter

/-- An external call whose declaration is marked runs in its own frame; a
call whose declaration is unmarked is the world's rule itself, so its run
is the old one. -/
theorem Func.extCallAwait_unmarked {M : Module d}
    {apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty →
      (fuel : Nat) → ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m) →
      BodyResult d m}
    {e : Extern d} {rs ts : List d.Ty} {args : List (DVal d)} {n : Nat}
    {enter : (k : Nat) → k ≤ n → Func d → List (DVal d) → BodyResult d m}
    (hm : e.marked = false) :
    Func.extCallAwait M apply e rs ts args n enter = apply M e.name ts args rs n enter := by
  simp only [Func.extCallAwait, hm, Bool.false_eq_true, ite_false]

/-- An interactive call runs the declaration's frame when the module gives a
marked signature for it, and the interaction's own rule otherwise. This is
the interpreter's dispatch of every external call when a world may call
back into the module, so a marked `byval`/`sret` declaration is framed in
the ordinary run. -/
@[irreducible] def CallInteraction.interactCall
    (apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty →
      (fuel : Nat) → ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m) →
      BodyResult d m)
    (M : Module d) (name : Name) (ts : List d.Ty) (args : List (DVal d)) (rs : List d.Ty)
    (n : Nat) (enter : (k : Nat) → k ≤ n → Func d → List (DVal d) → BodyResult d m) :
    BodyResult d m :=
  match M.externOf? name ts rs with
  | some e => Func.extCallAwait M apply e rs ts args n enter
  | none => apply M name ts args rs n enter

/-- When no declaration of the module carries a marker, the interpreter's
interactive dispatch is the world's rule itself: the frame of #53 is not
reached, so a callback theorem may use the old rule. This is the interim
assumption that #353 removes from the interpreter's callback theorems. -/
theorem CallInteraction.interactCall_unmarked {M : Module d} (hM : M.Unmarked)
    {apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty →
      (fuel : Nat) → ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m) →
      BodyResult d m}
    {name : Name} {ts : List d.Ty} {args : List (DVal d)} {rs : List d.Ty} {n : Nat}
    {enter : (k : Nat) → k ≤ n → Func d → List (DVal d) → BodyResult d m} :
    CallInteraction.interactCall apply M name ts args rs n enter =
      apply M name ts args rs n enter := by
  unfold CallInteraction.interactCall
  split
  · next e he =>
    have hm := Module.marked_false_of_externOf? hM he
    have hname := Module.externOf?_name he
    rw [Func.extCallAwait_unmarked (m := m) hm, hname]
  · rfl


end Koan
