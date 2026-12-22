import KoanTest.PlaceDialect
import KoanRef.MachineModes

/-!
`koan-ref`'s machine on the dialect of `KoanTest.PlaceDialect`, whose call
hooks do arithmetic (#53's stage 3d-3): each run here ends on the machine as
it ends in the spec's interpreter, so the machine runs `resultSlot`,
`enterArg` and `leaveResult` where `Func.callBody` and `Func.tailBody` run
them, the run's own start and each hop of a chain of tail calls included.
-/

namespace KoanTest.Place

open Koan Memory KoanRef

/-- How the machine's one path of a run ends, as `outcome` says it. -/
def leafOutcome : Option (List (Machine.Leaf PlaceDialect Empty × Nat)) → String
  | some [(.ok (.ok (.ret [⟨.inl (.int 8), .value v⟩])), _)] => s!"ret {v.toNat}"
  | some [(.ok (.ok (.ret [⟨.inl (.int 8), .poison⟩])), _)] => "ret poison"
  | some [(.ok (.ok (.ret _)), _)] => "ret other"
  | some [(.ok (.ok .fuelExhausted), _)] => "fuel"
  | some [(.ok (.error _), _)] => "stuck"
  | some [(.ub _, _)] => "ub"
  | _ => "other"

/-- The machine's run of `f` in its module on `%x = x`, with ten steps, from
the empty memories: each function here has the one parameter `%x : i8`. -/
def machineOn (f : Func PlaceDialect) (x : PoisonOr (BitVec 8)) : String :=
  if h : f.params.map (·.2) = [int 8] then
    leafOutcome (Machine.exhaustive (ε := Empty) (N := Unit) (unit := fun _ => 0)
      (placeModule f) Memories.empty f (h ▸ (.cons x .nil : HVector toType [int 8])) 10 16)
  else "other"

/-- The functions whose runs the checks below compare: each check of
`KoanTest.PlaceDialect` starts one of them. -/
def runs : List (Func PlaceDialect) :=
  [main "plain", main "bumped", main "slotted", main "bumpSlot", main "strict",
    both false, both true, picks 0, picks 1,
    ident "start" [.word "bump"] [.word "slot"], ident "start" [.word "strict"] [],
    tailer "t" "plain" [] [], tailer "t" "bumped" [] [], tailer "t" "strict" [] [],
    tailer "t" "hop" [] [], main "hop", main "slotHop"]

-- The machine and the spec's interpreter agree on each run, on a value and
-- on poison.
#guard runs.all fun f => [PoisonOr.value 5, .poison].all fun x => machineOn f x == runOn f x

-- Each hook shows in the machine's result: a `bump` parameter, a `slot`
-- result, both on the run's own start, a `strict` parameter on poison, and
-- the chain that gives its `slot` result once, in the final frame.
#guard machineOn (main "bumped") (.value 5) == "ret 7"
#guard machineOn (main "slotted") (.value 5) == "ret 106"
#guard machineOn (both false) (.value 5) == "ret 105"
#guard machineOn (ident "start" [.word "bump"] [.word "slot"]) (.value 5) == "ret 106"
#guard machineOn (main "strict") .poison == "ub"
#guard machineOn (tailer "t" "strict" [] []) .poison == "ub"
#guard machineOn (main "hop") (.value 5) == "ret 8"
#guard machineOn (main "slotHop") (.value 5) == "ret 106"

end KoanTest.Place
