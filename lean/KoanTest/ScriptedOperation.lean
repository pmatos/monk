import KoanTest.TraceDialect
import KoanRef.ScriptStart

/-! A selected operation and its caller share the script, including a failure
after an earlier successful response. The unselected path uses its ordinary
memory rule and consumes nothing. -/

namespace KoanTest.ScriptedOperation

open Koan Memory KoanRef.Machine KoanTest.TraceDialect

private abbrev Units := unitsOf lay

private instance : DialectDenote EmitDialect (StateT (Memories Unit Units) (ChoiceTree EmitOp)) where
  denote _ _ := MonadUB.ub "ordinary emit"
  exit _ _ := pure .ret
  pick _ _ _ := MonadUB.ub "no selected callee"

private def handler : OpHandler EmitDialect Nat Unit Nat Units where
  select
    | .emit => true
    | .ret => false
  respond op selected _ s := match op with
    | .ret => nomatch selected
    | .emit => match s.remaining with
      | [] => (.error (.misfit "no answer"), s)
      | 0 :: _ => (.error (.ub "world fault"), s)
      | next :: rest => (.ok .nil, { s with remaining := rest, revActs := next :: s.revActs })
  keeps op selected _ s := by
    cases op with
    | ret => nomatch selected
    | emit => dsimp only; split <;> simp_all

private def twice : Func EmitDialect :=
  { emitMain with body := { blocks := [{ label := "entry", params := [], body := emitOps.take 1 ++ emitOps }] } }

private def observe (script : List Nat) (ops : OpHandler EmitDialect Nat Unit Nat Units) :
    String × List Nat × List Nat := Id.run do
  let st : ScriptState Nat Unit Nat Units := ⟨⟨Memories.empty, []⟩, script, []⟩
  let run := scriptEntry (ε := EmitOp) emitModule
    (fun _ _ _ s => (.error (.misfit "undeclared call"), s)) twice .nil 12 st ops
  return match run with
    | .pure (.ok (.ok (.ret _)), w) => ("returned", w.revActs.reverse, w.remaining)
    | .pure (.error (.ub r), w) | .pure (.error (.misfit r), w) => (r, w.revActs.reverse, w.remaining)
    | _ => ("unexpected outcome", [], [])

#guard observe [4, 7, 9] handler == ("returned", [4, 7], [9])
#guard observe [4] handler == ("no answer", [4], [])
#guard observe [4, 0, 9] handler == ("world fault", [4], [0, 9])
#guard observe [4, 7] .none == ("ordinary emit", [], [4, 7])

end KoanTest.ScriptedOperation
