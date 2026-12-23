import Koan.Execution.ExternalCallPlaces
import KoanTest.PlaceDialect

/-!
The frame of a marked external call, at the world (#53, stage 3c-3, Q2 A).
The interpreter's interactive dispatch (`CallInteraction.interactCall`)
wraps a world's answer in the frame that `Func.extCallAwait` gives a
declaration with a marked place; these runs use the ordinary interpreter
entry with the production `.ofResponses` protocol, not an injected one. A
run whose dispatch stayed unframed would ask the world for the raw argument
and result types, and the guards below would fail. The runs show each part
of the frame to the world:

* a `bump` parameter's argument is the bumped value when the world sees it;
* a `slot` result is not asked of the world, which is handed the slot
  (`100`) ahead of the arguments, and the call's result is the slot's value
  acted on by `leaveResult` (`100` gives `200`);
* a callback the world makes runs inside the call's frame, and the frame
  still gives the call's result after it.

An unmarked declaration is the world's rule itself: the world sees the raw
argument and the call's result type.
-/

namespace KoanTest.PlaceFrame

open Koan KoanTest
open KoanTest.Place

/-- The declaration that the runs call, with the attributes `pa` on its
parameter and `ra` on its result. -/
def world (pa ra : List Attr) : Extern PlaceDialect :=
  { name := "world", params := [("x", int 8)], results := [int 8],
    paramAttrs := [pa], resultAttrs := [ra] }

/-- A callback that returns the value it is given. -/
def cb : Func PlaceDialect := ident "cb" [] []

/-- `@caller` calls `@world` on `%x` and returns what the call gives. -/
def caller : Func PlaceDialect :=
  fn "caller" [
    mk [("r", int 8)] (.call 8 "world") ["x"],
    mk [] (.ret 8) ["r"]]

/-- The declaration and the functions that the runs call. -/
def frameModule (pa ra : List Attr) : Module PlaceDialect :=
  { items := [.func caller, .func cb, .extern (world pa ra)], locs := [(0, .unknown)] }

/-- The run of `@caller` on `%x = x`, through the world rule that frames a
marked external call. -/
def run (pa ra : List Attr) (respond : Respond PlaceDialect (ChoiceTree Empty))
    (x : PoisonOr (BitVec 8)) : String :=
  outcome do
    let (body, env) ← liftExcept (caller.enter [⟨int 8, x⟩])
    match ← Func.runOps (m := ChoiceTree Empty)
        (protocol := CallInteraction.ofResponses respond)
        (frameModule pa ra) 10 caller env body with
    | .ret (vs, _) => pure (.ret vs)
    | .fuelExhausted => pure .fuelExhausted

/-- The `i8` value that the world sees in the argument list, if it has one. -/
def argValue : List (DVal PlaceDialect) → Nat
  | [⟨.inl (.int 8), .value v⟩] => v.toNat
  | _ => 0

/-- The `i8` values that the world sees in the argument list, in order; a
value of another type or a poison is `0`. -/
def argValues : List (DVal PlaceDialect) → List Nat
  | ⟨.inl (.int 8), .value v⟩ :: vs => v.toNat :: argValues vs
  | _ :: vs => 0 :: argValues vs
  | [] => []

/-- The world of a `slot` result: it sees the slot `100` and then the bumped
argument `6`, asks for no result, and finishes with none; the frame gives
the call's result. A raw argument, a missing slot or the raw result type
make it answer `99`, so an unframed run gives `99` rather than `200`. -/
def slotWorld (_mod : Module PlaceDialect) (name : Name) (_params : List PlaceDialect.Ty)
    (results : List PlaceDialect.Ty) : CallBoundary PlaceDialect → ChoiceTree Empty (CallResponse PlaceDialect)
  | .invoke args =>
    if name = "world" ∧ results = [] ∧ argValues args = [100, 6] then pure (.finish [])
    else pure (.finish [⟨int 8, .value 99⟩])
  | .returned _ => pure (.finish [])

/-- The world of an unmarked declaration: it sees the raw argument `5` and
the result type `i8`, and gives `6`. -/
def plainWorld (_mod : Module PlaceDialect) (name : Name) (params : List PlaceDialect.Ty) :
    List PlaceDialect.Ty → CallBoundary PlaceDialect → ChoiceTree Empty (CallResponse PlaceDialect)
  | results, .invoke args =>
    if name = "world" ∧ params = [int 8] ∧ results = [int 8] then
      pure (.finish [⟨int 8, .value (argValue args + 1)⟩])
    else pure (.finish [])
  | _, .returned _ => pure (.finish [])

/-- The world that calls back inside the frame: it sees the slot `100` and
the bumped argument `6`, asks for no result, invokes `@cb`, and finishes
after it returns. -/
def callbackWorld (_mod : Module PlaceDialect) (name : Name) (_params : List PlaceDialect.Ty)
    (results : List PlaceDialect.Ty) : CallBoundary PlaceDialect → ChoiceTree Empty (CallResponse PlaceDialect)
  | .invoke args =>
    if name = "world" ∧ results = [] ∧ argValues args = [100, 6] then
      pure (.invoke cb [⟨int 8, .value 6⟩])
    else pure (.finish [⟨int 8, .value 99⟩])
  | .returned _ => pure (.finish [])

-- A `slot` result's frame: the world is asked for no result, and the call's
-- result is `leaveResult`'s `100 + 100`.
#guard run [.word "bump"] [.word "slot"] slotWorld (.value 5) == "ret 200"
-- An unmarked declaration has no frame: the world sees `5` and `i8`, and
-- the call's result is what the world gives.
#guard run [] [] plainWorld (.value 5) == "ret 6"
-- A callback runs inside the frame, and the frame still gives the result.
#guard run [.word "bump"] [.word "slot"] callbackWorld (.value 5) == "ret 200"

end KoanTest.PlaceFrame
