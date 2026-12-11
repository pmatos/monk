import KoanTest.OverCore

/-!
A test-only dialect with tail calls (#54, ADR-2026-11-09-1553). No core op
makes a tail call yet, so this dialect is where the interpreter's rule for a
tail call runs: a terminator whose callee is named or picked calls it in
its caller's place and returns its results as the caller's own.

It extends the core dialect at the core's integers. `toy.tcall @f %x` is a
terminator that tail-calls `@f` on its operands, and `toy.ptcall [@f, @g,
…] %t, %x` one that tail-calls the function that `%t` selects in its table,
on `%x`. `toy.call @f %x` is an ordinary call. `toy.brz %x` goes to its
first successor when `%x` is zero and to its second otherwise, `toy.dec`
subtracts one, `toy.flip` chooses a bit, `toy.const` gives a constant, and
`toy.ret` returns.

The runs below are in the tree of choices, whose external call is UB. A
tail call is stuck when it names no function of the module, or one whose
result types are not its caller's; the rule of `toy.ptcall` is UB when it
picks a symbol that the run cannot tail-call. `KoanTest.TailMachine` runs
the same module on `koan-ref`'s machine, and checks the space promise.
-/

namespace KoanTest.Tail

/-- An op instance of the tail-call dialect, at `iN` with `N = w`. -/
inductive Op where
  | const (w : Nat) (k : BitVec w)
  | dec (w : Nat)
  | flip
  | brz (w : Nat)
  | call (w : Nat) (s : Koan.Name)
  | tcall (w : Nat) (s : Koan.Name)
  | ptcall (w : Nat) (table : List Koan.Name)
  | ret (w : Nat)
  deriving DecidableEq

end KoanTest.Tail

namespace KoanTest

open Koan

/-- The tail-call dialect: its ops, over the core dialect's types. -/
abbrev TailDialect : Dialect := OverCore Tail.Op

namespace Tail

/-- The type `iN` of the core, as a type of the tail-call dialect. -/
abbrev int (w : Nat) : Core.Ty ⊕ Empty := .inl (.int w)

/-- The operand types of an op: a picking op's selector comes first. -/
def Op.sig : Op → List (Core.Ty ⊕ Empty)
  | .const .. | .flip => []
  | .dec w | .brz w | .call w _ | .tcall w _ | .ret w => [int w]
  | .ptcall w _ => [int w, int w]

/-- The result types of an op: a terminator has none. -/
def Op.returnTypes : Op → List (Core.Ty ⊕ Empty)
  | .const w _ | .dec w | .call w _ => [int w]
  | .flip => [int 1]
  | .brz _ | .tcall .. | .ptcall .. | .ret _ => []

instance : DialectSignature TailDialect where
  sig := Op.sig
  returnTypes := Op.returnTypes
  isTerminator
    | .brz _ | .tcall .. | .ptcall .. | .ret _ => true
    | _ => false
  succCount
    | .brz _ => 2
    | _ => 0

/-- `toy.call` and `toy.tcall` name their callee, `toy.ptcall` picks it. -/
instance : DialectCall TailDialect where
  callee?
    | .call _ s | .tcall _ s => some (.fixed s)
    | .ptcall .. => some .picked
    | _ => none

/-- The symbol that the selector `t` picks in `table`, among those the run
can call (`ok`), or UB. -/
def pickIn {m : Type → Type} [Monad m] [MonadUB m] {w : Nat} (table : List Name)
    (ok : Name → Bool) : PoisonOr (BitVec w) → m Name
  | .poison => MonadUB.ub "the selector is poison"
  | .value t => match table[t.toNat]? with
    | none => MonadUB.ub "the selector picks no entry of the table"
    | some s => if ok s then pure s else MonadUB.ub "the run cannot call the entry it picks"

/-- `toy.dec`: one less, and poison of poison. -/
def decValue (w : Nat) : PoisonOr (BitVec w) → PoisonOr (BitVec w)
  | .value x => .value (x - 1)
  | .poison => .poison

/-- The rule of each op that is not a terminator. -/
def Op.denote {m : Type → Type} [Monad m] [MonadUB m] [MonadChoice m] : (op : Op) →
    HVector toType (Koan.sig (d := TailDialect) op) →
    m (HVector toType (Koan.returnTypes (d := TailDialect) op))
  | .const _ k, .nil => pure (.cons (.value k) .nil)
  | .dec w, .cons a .nil => pure (.cons (decValue w a) .nil)
  | .flip, .nil => do
    let b ← MonadChoice.choose 1
    pure (.cons (.value b) .nil)
  | _, _ => MonadUB.ub "the op is a call or a terminator"

/-- Where each terminator goes: `toy.brz` to its first successor at zero,
to its second otherwise, and UB on poison; `toy.ret` returns. -/
def Op.exit {m : Type → Type} [Monad m] [MonadUB m] : (op : Op) →
    HVector toType (Koan.sig (d := TailDialect) op) → m Exit
  | .brz _, .cons (.value x) .nil => pure (.goto (if x = 0 then 0 else 1))
  | .brz _, .cons .poison .nil => MonadUB.ub "the branch is on poison"
  | .ret _, _ => pure .ret
  | _, _ => MonadUB.ub "a call runs its callee"

/-- The rule of `toy.ptcall`, which picks its callee. -/
def Op.pick {m : Type → Type} [Monad m] [MonadUB m] : (op : Op) → (Name → Bool) →
    HVector toType (Koan.sig (d := TailDialect) op) → m Name
  | .ptcall _ table, ok, .cons t _ => pickIn table ok t
  | _, _, _ => MonadUB.ub "the op picks no callee"

instance {m : Type → Type} [Monad m] [MonadUB m] [MonadChoice m] : DialectDenote TailDialect m where
  denote := Op.denote
  exit := Op.exit
  pick := Op.pick

/-- The dialect names no hook, so its calls do the default. -/
instance {m : Type → Type} [Monad m] [MonadUB m] [MonadChoice m] : HooksDefault TailDialect m :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The dialect's hooks are the defaults: a call's slots, arguments and
results are trees that return at once. -/
theorem slots_run (as : List (List Attr)) (ts : List TailDialect.Ty) (S : Memory.Memories Unit (fun _ => 0)) :
    ∃ os, (resultSlots (m := StateT (Memory.Memories Unit (fun _ => 0)) (ChoiceTree Empty)) as ts).run S = .pure (os, S) := by
  obtain ⟨os, h⟩ := HooksDefault.resultSlots_eq (d := TailDialect) (m := StateT (Memory.Memories Unit (fun _ => 0)) (ChoiceTree Empty)) inferInstance as ts
  exact ⟨os, by rw [h]; rfl⟩

theorem args_run (as : List (List Attr)) (vs : List (DVal TailDialect)) (S : Memory.Memories Unit (fun _ => 0)) :
    (enterArgs (m := StateT (Memory.Memories Unit (fun _ => 0)) (ChoiceTree Empty)) as vs).run S = .pure (vs, S) := by
  rw [HooksDefault.enterArgs_eq (d := TailDialect) (m := StateT (Memory.Memories Unit (fun _ => 0)) (ChoiceTree Empty)) inferInstance]; rfl

theorem leave_run (as : List (List Attr)) (slots : List (Option (DVal TailDialect)))
    (vs : List (DVal TailDialect)) (S : Memory.Memories Unit (fun _ => 0)) :
    (leaveResults (m := StateT (Memory.Memories Unit (fun _ => 0)) (ChoiceTree Empty)) as slots vs).run S = .pure (vs, S) := by
  rw [HooksDefault.leaveResults_eq (d := TailDialect) (m := StateT (Memory.Memories Unit (fun _ => 0)) (ChoiceTree Empty)) inferInstance]; rfl

/-- In the tree of choices, which has no world, an external call is UB. -/
instance : DialectExtCall TailDialect (ChoiceTree Empty) := ⟨fun _ _ _ => MonadUB.ub extCallUB⟩

/-! # Functions -/

/-- An op with no regions or successors, at location `0`. -/
def mk (results : List (Name × (Core.Ty ⊕ Empty))) (o : Op) (operands : List Name) :
    Operation TailDialect :=
  { results, op := o, operands, succs := [], regions := [], loc := 0 }

/-- `toy.brz %x, ^done, ^rec`. -/
def brz : Operation TailDialect :=
  { mk [] (.brz 8) ["x"] with succs := [⟨"done", []⟩, ⟨"rec", []⟩] }

/-- A function of one `i8` parameter `%x` and one `i8` result that counts
`%x` down to zero, then returns it, where `rec` is the block that takes
one off. -/
def countdown (name : Name) (rec : List (Operation TailDialect)) : Func TailDialect where
  name := name
  params := [("x", int 8)]
  results := [int 8]
  body := { blocks := [⟨"entry", [], [brz]⟩, ⟨"done", [], [mk [] (.ret 8) ["x"]]⟩,
    ⟨"rec", [], rec⟩] }

/-- `@count` tail-calls itself on `%x - 1`. -/
def count : Func TailDialect :=
  countdown "count" [mk [("y", int 8)] (.dec 8) ["x"], mk [] (.tcall 8 "count") ["y"]]

/-- `@deep` calls itself on `%x - 1` and returns what the call returns. -/
def deep : Func TailDialect :=
  countdown "deep" [mk [("y", int 8)] (.dec 8) ["x"], mk [("r", int 8)] (.call 8 "deep") ["y"],
    mk [] (.ret 8) ["r"]]

/-- `@countf` chooses a bit, then tail-calls itself on `%x - 1`. -/
def countf : Func TailDialect :=
  countdown "countf" [mk [("c", int 1)] .flip [], mk [("y", int 8)] (.dec 8) ["x"],
    mk [] (.tcall 8 "countf") ["y"]]

/-- `@deepf` chooses a bit, then calls itself on `%x - 1`. -/
def deepf : Func TailDialect :=
  countdown "deepf" [mk [("c", int 1)] .flip [], mk [("y", int 8)] (.dec 8) ["x"],
    mk [("r", int 8)] (.call 8 "deepf") ["y"], mk [] (.ret 8) ["r"]]

/-- A function of one `i8` parameter `%x`, of the results `rs`, whose one
block is `ops`. -/
def fn (name : Name) (rs : List (Core.Ty ⊕ Empty)) (ops : List (Operation TailDialect)) :
    Func TailDialect where
  name := name
  params := [("x", int 8)]
  results := rs
  body := { blocks := [⟨"entry", [], ops⟩] }

/-- `@wide` returns an `i16`, so no function of an `i8` result can
tail-call it. -/
def wide : Func TailDialect :=
  fn "wide" [int 16] [mk [("y", int 16)] (.const 16 7) [], mk [] (.ret 16) ["y"]]

/-- `@towide` tail-calls `@wide`, whose result types are not its own. -/
def towide : Func TailDialect := fn "towide" [int 8] [mk [] (.tcall 8 "wide") ["x"]]

/-- `@tonone` tail-calls `@none`, which names nothing. -/
def tonone : Func TailDialect := fn "tonone" [int 8] [mk [] (.tcall 8 "none") ["x"]]

/-- `@ext`, an external declaration from `i8` to `i8`. -/
def ext : Extern TailDialect := { name := "ext", params := [("a", int 8)], results := [int 8] }

/-- `@toext` tail-calls `@ext`, a declaration, which a tail call cannot
name. -/
def toext : Func TailDialect := fn "toext" [int 8] [mk [] (.tcall 8 "ext") ["x"]]

/-- `@outer` calls `@countf` on `%x` by `call` and returns what it returns:
a chain of tail calls under one call that is not a tail call. -/
def outer : Func TailDialect :=
  fn "outer" [int 8] [mk [("r", int 8)] (.call 8 "countf") ["x"], mk [] (.ret 8) ["r"]]

/-- `@sel` tail-calls the entry of `[@count, @wide, @none, @ext]` that its
parameter `%t` picks, on `%x`. -/
def sel : Func TailDialect :=
  { fn "sel" [int 8] [mk [] (.ptcall 8 ["count", "wide", "none", "ext"]) ["t", "x"]] with
    params := [("t", int 8), ("x", int 8)] }

/-- The module of the functions and the declaration. -/
def tailModule : Module TailDialect :=
  { items := [.func count, .func deep, .func countf, .func deepf, .func wide, .func towide,
      .func tonone, .extern ext, .func toext, .func outer, .func sel], locs := [(0, .unknown)] }

/-! # Runs -/

/-- How a run in the tree of choices ends, for the checks below: the value
it returns, UB, out of fuel, or stuck. -/
def outcome (t : ExceptT Stuck (ChoiceTree Empty) (Result (List (DVal TailDialect)))) : String :=
  match t.run with
  | .pure (.ok (.ret [⟨.inl (.int 8), .value v⟩])) => s!"ret {v.toNat}"
  | .pure (.ok (.ret _)) => "ret other"
  | .pure (.ok .fuelExhausted) => "fuel"
  | .pure (.error _) => "stuck"
  | .ub _ => "ub"
  | .choose .. => "choose"
  | _ => "other"

/-- The argument `%x = x` of a function of one `i8` parameter. -/
def arg1 (f : Func TailDialect) (x : BitVec 8) : Option (HVector toType (f.params.map (·.2))) :=
  if h : f.params.map (·.2) = [int 8] then
    some (h ▸ (.cons (.value x) .nil : HVector toType [int 8]))
  else none

/-- The run of the one-parameter function `f` of the module on `%x = x`,
with `fuel` steps. -/
def run1 (f : Func TailDialect) (x : BitVec 8) (fuel : Nat) : String :=
  match arg1 f x with
  | some args => outcome (Func.run (m := ChoiceTree Empty) tailModule f args fuel)
  | none => "other"

-- `@count` and `@deep` count down to zero.
#guard [0, 1, 5, 100].all fun x => run1 count x 1000 == "ret 0"
#guard [0, 1, 5, 100].all fun x => run1 deep x 1000 == "ret 0"
-- `@count` takes three steps a level, the branch, `toy.dec` and the tail
-- call, and two at zero, the branch and the return: `3x + 2` in all.
#guard [0, 1, 5, 100].all fun x => run1 count x (3 * x.toNat + 2) == "ret 0"
#guard [1, 5, 100].all fun x => run1 count x (3 * x.toNat + 1) == "fuel"
-- `@deep` takes a fourth, the return after the call: `4x + 2` in all.
#guard [0, 1, 5, 50].all fun x => run1 deep x (4 * x.toNat + 2) == "ret 0"
#guard [1, 5, 50].all fun x => run1 deep x (4 * x.toNat + 1) == "fuel"
-- A tail call to a function of other result types, to no function, or to a
-- declaration, is stuck.
#guard run1 towide 3 10 == "stuck"
#guard run1 tonone 3 10 == "stuck"
#guard run1 toext 3 10 == "stuck"
-- `@countf` chooses at each level.
#guard run1 countf 2 100 == "choose"

/-- The run of `@sel` on the selector `t` and `%x = 4`, with `fuel` steps. -/
def runSel (t : PoisonOr (BitVec 8)) (fuel : Nat := 100) : String :=
  outcome (Func.run (m := ChoiceTree Empty) tailModule sel (.cons t (.cons (.value 4) .nil)) fuel)

-- The selector picks `@count`, which returns `0`.
#guard runSel (.value 0) == "ret 0"
-- `@wide` has other result types, `@none` names nothing, and `@ext` is a
-- declaration, which a tail call cannot call: UB, as is a poison selector
-- and one past the table.
#guard [1, 2, 3, 4].all fun t => runSel (.value t) == "ub"
#guard runSel .poison == "ub"
-- The pick takes a step and the tail call one more, then `@count` runs.
#guard runSel (.value 0) (2 + 3 * 4 + 2) == "ret 0"
#guard runSel (.value 0) (2 + 3 * 4 + 1) == "fuel"
#guard runSel (.value 0) 1 == "fuel"

end Tail

end KoanTest
