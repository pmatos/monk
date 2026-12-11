import KoanTest.OverCore

/-!
A test-only dialect whose calls do something visible at the places of a
signature (#53, stage 3c), so that each call that starts a function, the
run's own start included, is seen to run `DialectDenote.resultSlot`,
`enterArg` and `leaveResult`. The core's `byval` and `sret` copy memory
there; this dialect does arithmetic, so a run's result shows each hook.

Every shipped dialect keeps the defaults, so this is the one dialect whose
hooks are not `HooksDefault`. It extends the core dialect at the core's
integers:

* a parameter marked `bump` receives its argument plus one;
* a result marked `slot` gets the slot `100`, and the call's result is the
  callee's value plus its slot;
* a parameter marked `strict` makes a poison argument UB.

`toy.const`, `toy.inc`, `toy.ret` and `toy.ret2` give a constant, add one,
and return one value or two;
`toy.call @f` calls `@f`, `toy.call2 @f` calls `@f` for two results,
`toy.pcall [@f, …] %t, …` calls the entry that `%t` picks, and `toy.tail @f`
tail-calls `@f`.

Each hop of a chain of tail calls runs its callee's `enterArg`; the call
that began the chain makes the result slots and runs `leaveResult` once,
in the final frame (#53's stage 3b, the human's ruling on #260).
-/

namespace KoanTest.Place

/-- An op instance of the dialect, at `iN` with `N = w`. -/
inductive Op where
  | const (w : Nat) (k : BitVec w)
  | inc (w : Nat)
  | call (w : Nat) (s : Koan.Name)
  | call2 (w : Nat) (s : Koan.Name)
  | pcall (w : Nat) (table : List Koan.Name)
  | ret (w : Nat)
  | ret2 (w : Nat)
  | tail (w : Nat) (s : Koan.Name)
  deriving DecidableEq

end KoanTest.Place

namespace KoanTest

open Koan

/-- The dialect: its ops, over the core dialect's types. -/
abbrev PlaceDialect : Dialect := OverCore Place.Op

namespace Place

/-- The type `iN` of the core, as a type of the dialect. -/
abbrev int (w : Nat) : Core.Ty ⊕ Empty := .inl (.int w)

/-- The operand types of an op: a picking call's selector comes first. -/
def Op.sig : Op → List (Core.Ty ⊕ Empty)
  | .const .. => []
  | .inc w | .call w _ | .call2 w _ | .ret w | .tail w _ => [int w]
  | .pcall w _ | .ret2 w => [int w, int w]

/-- The result types of an op. -/
def Op.returnTypes : Op → List (Core.Ty ⊕ Empty)
  | .const w _ | .inc w | .call w _ | .pcall w _ => [int w]
  | .call2 w _ => [int w, int w]
  | .ret _ | .ret2 _ | .tail .. => []

instance : DialectSignature PlaceDialect where
  sig := Op.sig
  returnTypes := Op.returnTypes
  isTerminator
    | .ret _ | .ret2 _ | .tail .. => true
    | _ => false
  succCount _ := 0

/-- `toy.call`, `toy.call2` and `toy.tail` call a fixed symbol, and
`toy.pcall` picks one. -/
instance : DialectCall PlaceDialect where
  callee?
    | .call _ s | .call2 _ s | .tail _ s => some (.fixed s)
    | .pcall .. => some .picked
    | _ => none

/-- Whether the attributes hold the word `w`. -/
def hasWord (w : String) : List Attr → Bool
  | [] => false
  | .word v :: as => v == w || hasWord w as
  | _ :: as => hasWord w as

/-- One more, and poison of poison. -/
def incValue (w : Nat) : PoisonOr (BitVec w) → PoisonOr (BitVec w)
  | .value x => .value (x + 1)
  | .poison => .poison

/-- The sum of two values, poison if either is. -/
def addValue (w : Nat) : PoisonOr (BitVec w) → PoisonOr (BitVec w) → PoisonOr (BitVec w)
  | .value x, .value y => .value (x + y)
  | _, _ => .poison

/-- The symbol that the selector picks in `table`, among those the run can
call, or UB. -/
def pickIn {m : Type → Type} [Monad m] [MonadUB m] {w : Nat} (table : List Name)
    (ok : Name → Bool) : PoisonOr (BitVec w) → m Name
  | .poison => MonadUB.ub "the selector is poison"
  | .value t => match table[t.toNat]? with
    | none => MonadUB.ub "the selector picks no entry of the table"
    | some s => if ok s then pure s else MonadUB.ub "the run cannot call the entry it picks"

/-- The rule of each op. -/
def Op.denote {m : Type → Type} [Monad m] [MonadUB m] : (op : Op) →
    HVector toType (Koan.sig (d := PlaceDialect) op) →
    m (HVector toType (Koan.returnTypes (d := PlaceDialect) op))
  | .const _ k, .nil => pure (.cons (.value k) .nil)
  | .inc w, .cons a .nil => pure (.cons (incValue w a) .nil)
  | .call .., _ | .call2 .., _ | .pcall .., _ | .tail .., _ => MonadUB.ub "a call runs its callee"
  | .ret _, _ | .ret2 _, _ => MonadUB.ub "a terminator exits"

/-- The exit of each op: `toy.ret` and `toy.ret2` return. -/
def Op.exit {m : Type → Type} [Monad m] [MonadUB m] : (op : Op) →
    HVector toType (Koan.sig (d := PlaceDialect) op) → m Exit
  | .ret _, _ | .ret2 _, _ => pure .ret
  | _, _ => MonadUB.ub "not a terminator"

/-- The rule of `toy.pcall`, which picks its callee. -/
def Op.pick {m : Type → Type} [Monad m] [MonadUB m] : (op : Op) → (Name → Bool) →
    HVector toType (Koan.sig (d := PlaceDialect) op) → m Name
  | .pcall _ table, ok, .cons t _ => pickIn table ok t
  | _, _, _ => MonadUB.ub "the op picks no callee"

/-- What a parameter with the attributes `as` receives for `x`. -/
def enter {m : Type → Type} [Monad m] [MonadUB m] (as : List Attr) (w : Nat)
    (x : PoisonOr (BitVec w)) : m (PoisonOr (BitVec w)) :=
  match hasWord "strict" as, x with
  | true, .poison => MonadUB.ub "a strict parameter receives poison"
  | _, x => pure (if hasWord "bump" as then incValue w x else x)

instance {m : Type → Type} [Monad m] [MonadUB m] : DialectDenote PlaceDialect m where
  denote := Op.denote
  exit := Op.exit
  pick := Op.pick
  resultSlot
    | as, .inl (.int _) => pure (if hasWord "slot" as then some (.value 100) else none)
    | _, _ => pure none
  enterArg
    | as, .inl (.int w), x => enter as w x
    | _, _, x => pure x
  leaveResult
    | as, .inl (.int w), some y, x => pure (if hasWord "slot" as then addValue w x y else x)
    | _, _, _, x => pure x

/-- In the tree of choices, which has no world, an external call is UB. -/
instance : DialectExtCall PlaceDialect (ChoiceTree Empty) := ⟨fun _ _ _ => MonadUB.ub extCallUB⟩

/-! # Runs -/

/-- An op of the dialect with no regions, at location `0`. -/
def mk (results : List (Name × (Core.Ty ⊕ Empty))) (o : Op) (operands : List Name) :
    Operation PlaceDialect :=
  { results, op := o, operands, succs := [], regions := [], loc := 0 }

/-- A function of one `i8` parameter `%x` and one result, of the ops `ops`. -/
def fn (name : Name) (ops : List (Operation PlaceDialect)) : Func PlaceDialect where
  name := name
  params := [("x", int 8)]
  results := [int 8]
  body := { blocks := [⟨"entry", [], ops⟩] }

/-- A function that returns `%x`, with the attributes `pa` on its parameter and `ra`
on its result. -/
def ident (name : Name) (pa ra : List Attr) : Func PlaceDialect :=
  { fn name [mk [] (.ret 8) ["x"]] with paramAttrs := [pa], resultAttrs := [ra] }

/-- `@two` returns `%x` twice: its first result is marked `slot`, its
second is not. -/
def two : Func PlaceDialect :=
  { fn "two" [mk [] (.ret2 8) ["x", "x"]] with
    results := [int 8, int 8], resultAttrs := [[.word "slot"], []] }

/-- `@main` calls `@callee` on `%x`, then adds one. -/
def main (callee : Name) : Func PlaceDialect :=
  fn "main" [
    mk [("r", int 8)] (.call 8 callee) ["x"],
    mk [("s", int 8)] (.inc 8) ["r"],
    mk [] (.ret 8) ["s"]]

/-- `@both` calls `@two` and returns its first result, or its second
plus one. -/
def both (second : Bool) : Func PlaceDialect :=
  fn "both" [
    mk [("a", int 8), ("b", int 8)] (.call2 8 "two") ["x"],
    mk [("s", int 8)] (.inc 8) ["b"],
    mk [] (.ret 8) [if second then "s" else "a"]]

/-- `@picks` calls the entry of `[@plain, @bumped]` that the selector `t`
picks, on `%x`. -/
def picks (t : BitVec 8) : Func PlaceDialect :=
  fn "picks" [
    mk [("t", int 8)] (.const 8 t) [],
    mk [("r", int 8)] (.pcall 8 ["plain", "bumped"]) ["t", "x"],
    mk [] (.ret 8) ["r"]]

/-- A function that tail-calls `@callee` on `%x`, with the attributes `pa`
on its parameter and `ra` on its result. -/
def tailer (name callee : Name) (pa ra : List Attr) : Func PlaceDialect :=
  { fn name [mk [] (.tail 8 callee) ["x"]] with paramAttrs := [pa], resultAttrs := [ra] }

/-- The callees: `@plain` with no attributes, `@bumped` whose parameter is
`bump`, `@slotted` whose result is `slot`, `@strict` whose parameter is
`strict`, `@bumpSlot` whose parameter is `bump` and result `slot`, and
`@two`; `@hop`, whose parameter is `bump`, tail-calls `@bumped`, and
`@slotHop`, whose result is `slot`, tail-calls `@slotted`. -/
def callees : List (Func PlaceDialect) :=
  [ident "plain" [] [], ident "bumped" [.word "bump"] [], ident "slotted" [] [.word "slot"],
    ident "strict" [.word "strict"] [], ident "bumpSlot" [.word "bump"] [.word "slot"], two,
    tailer "hop" "bumped" [.word "bump"] [], tailer "slotHop" "slotted" [] [.word "slot"]]

/-- The module of the callees and `f`. -/
def placeModule (f : Func PlaceDialect) : Module PlaceDialect :=
  { items := (callees ++ [f]).map .func, locs := [(0, .unknown)] }

/-- How a run in the tree of choices ends, for the checks below: the value
it returns, UB, out of fuel, or stuck. -/
def outcome (t : ExceptT Stuck (ChoiceTree Empty) (Result (List (DVal PlaceDialect)))) :
    String :=
  match t.run with
  | .pure (.ok (.ret [⟨.inl (.int 8), .value v⟩])) => s!"ret {v.toNat}"
  | .pure (.ok (.ret [⟨.inl (.int 8), .poison⟩])) => "ret poison"
  | .pure (.ok (.ret _)) => "ret other"
  | .pure (.ok .fuelExhausted) => "fuel"
  | .pure (.error _) => "stuck"
  | .ub _ => "ub"
  | _ => "other"

/-- The run of `f` in its module on `%x = x`, with ten steps, as `Func.run`
runs it: each function here has the one parameter `%x : i8`. -/
def runOn (f : Func PlaceDialect) (x : PoisonOr (BitVec 8)) : String :=
  outcome do
    match ← Func.callWith (m := ChoiceTree Empty)
        (fun g env os => Func.runOps (placeModule f) 10 g env os) f [⟨int 8, x⟩] with
    | .ret (vs, _) => pure (.ret vs)
    | .fuelExhausted => pure .fuelExhausted

-- A callee with no marked place returns its argument: `5`, plus one.
#guard runOn (main "plain") (.value 5) == "ret 6"
-- A `bump` parameter receives `6` for `5`.
#guard runOn (main "bumped") (.value 5) == "ret 7"
-- A `slot` result is the callee's `5` plus the slot's `100`.
#guard runOn (main "slotted") (.value 5) == "ret 106"
-- Both at once: `5 + 1 + 100`, plus one.
#guard runOn (main "bumpSlot") (.value 5) == "ret 107"
-- A `strict` parameter: `5` passes, and poison is UB, where `@plain` passes it.
#guard runOn (main "strict") (.value 5) == "ret 6"
#guard runOn (main "strict") .poison == "ub"
#guard runOn (main "plain") .poison == "ret poison"
-- Each result has its own place: the first of `@two` is `slot`, the second is not.
#guard runOn (both false) (.value 5) == "ret 105"
#guard runOn (both true) (.value 5) == "ret 6"
-- A picked callee runs its hooks as a named one does.
#guard runOn (picks 0) (.value 5) == "ret 5"
#guard runOn (picks 1) (.value 5) == "ret 6"
-- The run's own start is a call: it runs the hooks of the function it starts.
#guard runOn (ident "start" [.word "bump"] [.word "slot"]) (.value 5) == "ret 106"
#guard runOn (ident "start" [.word "strict"] []) .poison == "ub"
-- A tail call gives each argument to its callee through the callee's place:
-- `@bumped` receives `6` for `5`, and a `strict` callee makes poison UB.
#guard runOn (tailer "t" "plain" [] []) (.value 5) == "ret 5"
#guard runOn (tailer "t" "bumped" [] []) (.value 5) == "ret 6"
#guard runOn (tailer "t" "strict" [] []) (.value 5) == "ret 5"
#guard runOn (tailer "t" "strict" [] []) .poison == "ub"
-- Each hop of a chain runs its callee's place: `@hop` receives `6`, then `@bumped` `7`.
#guard runOn (tailer "t" "hop" [] []) (.value 5) == "ret 7"
#guard runOn (main "hop") (.value 5) == "ret 8"
-- The call that began the chain gives its `slot` result once, in the final frame:
-- `@slotHop`'s `5` plus `100`, not plus `200`, then plus one.
#guard runOn (main "slotHop") (.value 5) == "ret 106"

end Place

end KoanTest
