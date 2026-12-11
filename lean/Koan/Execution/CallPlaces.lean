import Koan.Execution.RunParts
import Koan.Execution.SetRuns
import Koan.Execution.Propagation
import Koan.Syntax.FuncAttrs

/-!
# Where a call starts its callee

The interpreter starts a function of the module in one way at each place
that is not a tail call: a call of a fixed or a picked callee, a callback
that a world makes, and the run's first function. `Func.callWith` is that
one way, and it runs what a call does at the places of its callee's
signature (`DialectDenote.resultSlot`, `enterArg` and `leaveResult`, #53):

* The arguments are checked against the callee's parameter types, and the
  callee's entry block is found, before anything else, so that a call that
  is stuck is stuck before any memory changes.
* In the frame where the call starts, each result gets its slot, in order.
  A run's first function, and a callback that a world makes, start where
  no koan function has a frame of its own: a slot made there lives as long
  as the run.
* The callee's frame is entered. Each argument becomes, in order, what the
  callee receives at its parameter, and the callee runs from its entry
  block, in an environment that binds each parameter to it.
* When the callee returns, each value it returns becomes, in order, the
  call's result, given its slot, and only then is the callee's frame left.
  When the callee made tail calls, that frame is the last tail callee's,
  which it kept (`docs/decisions/semantics-m1-call-ledger-tail.md`).

None of this takes a step of fuel. A dialect that leaves the three
operations at their defaults has the call it had before them
(`Func.callBody_defaults`): no slot, and each argument and result as it
is.

A proper tail call starts its callee through `Func.tailBody`, in the
frame that replaces its caller's: each argument becomes what the callee
receives, and the callee runs. That is all a hop does (the human's ruling
on #260, 2026-12-09). The call that began the chain of tail calls made the
slots of its results, and it gives its results from the values the last
callee returns, by `leaveResult`, in that callee's frame, which it then
leaves. So the argument places run at every hop, and the result places
once for the chain. With the defaults, a tail call is its callee's body in
a frame of its own (`Func.tailBody_defaults`). Validation of a tail call
against its callee's result places comes with the core's rule, stage 4 of
#53.

A run theorem that is about calls reasons about `Func.callWith` and
`Func.callBody` through the lemmas of its layer, not through their
unfolding.
-/

namespace Koan

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] {m : Type → Type}
  [Monad m] [DialectDenote d m]

/-- The slots of results of the types `ts`, whose attributes are `as`, in
order: each the memory that the call fills for it, if any. -/
def resultSlots : List (List Attr) → List d.Ty → m (List (Option (DVal d)))
  | as :: ass, t :: ts => do
    let o ← DialectDenote.resultSlot as t
    let os ← resultSlots ass ts
    pure (o.map (⟨t, ·⟩) :: os)
  | _, _ => pure []

/-- What a callee receives for the arguments `vs` of parameters whose
attributes are `as`, in order. -/
def enterArgs : List (List Attr) → List (DVal d) → m (List (DVal d))
  | as :: ass, ⟨t, x⟩ :: vs => do
    let y ← DialectDenote.enterArg as t x
    let ys ← enterArgs ass vs
    pure (⟨t, y⟩ :: ys)
  | _, vs => pure vs

/-- A slot as a value of the type `t`, when it is one. -/
def slotAt (t : d.Ty) : Option (DVal d) → Option (toType t)
  | some ⟨t', y⟩ => if h : t' = t then some (h ▸ y) else none
  | none => none

/-- The call's results for the values `vs` that the callee returns, given
the results' attributes `as` and slots, in order. -/
def leaveResults : List (List Attr) → List (Option (DVal d)) → List (DVal d) → m (List (DVal d))
  | as :: ass, slots, ⟨t, x⟩ :: vs => do
    let y ← DialectDenote.leaveResult as t (slotAt t (slots.headD none)) x
    let ys ← leaveResults ass slots.tail vs
    pure (⟨t, y⟩ :: ys)
  | _, _, vs => pure vs

variable [MonadFrame m]

/-- What a call of `g` on the values `args` does once its callee's entry
block `body` is found: each result gets its slot, and then, in the
callee's frame, the callee receives its arguments, runs by `run`, and
gives the call's results. -/
@[irreducible] def Func.callBody (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) (body : List (Operation d)) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) := do
  let slots ← ExceptT.lift (resultSlots g.resultAttrsAll g.results)
  inFrame do
    let args' ← ExceptT.lift (enterArgs g.paramAttrsAll args)
    match ← run g (g.bindParams args') body with
    | .fuelExhausted => pure .fuelExhausted
    | .ret (vs, k) => do
      let ws ← ExceptT.lift (leaveResults g.resultAttrsAll slots vs)
      pure (.ret (ws, k))

/-- What a tail call of `g` on the values `args` does once its callee's
entry block `body` is found: in the frame that replaces the caller's, each
argument becomes what the callee receives at its parameter, and the callee
runs by `run`. The call that began the chain of tail calls holds the
results' slots and runs their `leaveResult` on the values the last callee
returns, in that frame, before its call leaves it. So only the argument
place runs at a hop, and the results' places run once, for the chain. -/
@[irreducible] def Func.tailBody (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) (body : List (Operation d)) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) :=
  inTail do
    let args' ← ExceptT.lift (enterArgs g.paramAttrsAll args)
    run g (g.bindParams args') body

/-- A call of the function `g` of the module on the values `args`, whose
body runs by `run`: the arguments are checked, and then the call does
what `Func.callBody` says. -/
@[irreducible] def Func.callWith (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) : ExceptT Stuck m (Result (List (DVal d) × Nat)) := do
  let (body, _) ← liftExcept (g.enter args)
  Func.callBody run g args body

/-- A call whose callee can be entered does what its body says. -/
theorem Func.callWith_ok [LawfulMonad m] {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} {genv : Env d} (hen : g.enter args = .ok (body, genv)) :
    Func.callWith run g args = Func.callBody run g args body := by
  rw [Func.callWith, hen]
  exact pure_bind _ _

omit [DecidableEq d.Ty] [DialectSignature d] [DialectDenote d m] [MonadFrame m] in
/-- An error, then anything, is the error. -/
theorem liftExcept_error_bind [LawfulMonad m] {α β : Type} (st : Stuck)
    (k : α → ExceptT Stuck m β) :
    (liftExcept (.error st : Except Stuck α) : ExceptT Stuck m α) >>= k = liftExcept (.error st) :=
  ExceptT.ext (by simp [liftExcept, ExceptT.run_throw])

/-- A call whose callee cannot be entered is stuck there. -/
theorem Func.callWith_error [LawfulMonad m] {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {st : Stuck} (hen : g.enter args = .error st) :
    Func.callWith run g args = liftExcept (.error st) := by
  rw [Func.callWith, hen]
  exact liftExcept_error_bind _ _

/-- A call, then `k`: the callee's entry, then what its body says, then
`k`. -/
theorem Func.callWith_bind [LawfulMonad m] {β : Type} {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {k : Result (List (DVal d) × Nat) → ExceptT Stuck m β} :
    Func.callWith run g args >>= k =
      liftExcept (g.enter args) >>= fun p => Func.callBody run g args p.1 >>= k := by
  cases hen : g.enter args with
  | ok p =>
    obtain ⟨body, genv⟩ := p
    rw [Func.callWith_ok hen]
    simp [liftExcept]
  | error st => rw [Func.callWith_error hen, liftExcept_error_bind, liftExcept_error_bind]

/-! # The defaults give the call they gave before -/

/-- The three operations of a call's places as their defaults: no slot,
and each argument and result as it is. -/
class HooksDefault (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (m : Type → Type)
    [Monad m] [DialectDenote d m] : Prop where
  resultSlot : ∀ as t, DialectDenote.resultSlot (d := d) (m := m) as t = pure none
  enterArg : ∀ as t x, DialectDenote.enterArg (d := d) (m := m) as t x = pure x
  leaveResult : ∀ as t s x, DialectDenote.leaveResult (d := d) (m := m) as t s x = pure x

omit [DecidableEq d.Ty] [MonadFrame m] in
theorem HooksDefault.resultSlots_eq [LawfulMonad m] (h : HooksDefault d m) :
    ∀ (as : List (List Attr)) (ts : List d.Ty), ∃ os,
      (resultSlots as ts : m (List (Option (DVal d)))) = pure os
  | as :: ass, t :: ts => by
    obtain ⟨os, hos⟩ := h.resultSlots_eq ass ts
    exact ⟨none :: os, by simp [resultSlots, h.resultSlot, hos]⟩
  | [], _ => ⟨[], by simp [resultSlots]⟩
  | _ :: _, [] => ⟨[], by simp [resultSlots]⟩

omit [DecidableEq d.Ty] [MonadFrame m] in
theorem HooksDefault.enterArgs_eq [LawfulMonad m] (h : HooksDefault d m) :
    ∀ (as : List (List Attr)) (vs : List (DVal d)), (enterArgs as vs : m (List (DVal d))) = pure vs
  | as :: ass, ⟨t, x⟩ :: vs => by simp [enterArgs, h.enterArg, h.enterArgs_eq ass vs]
  | [], _ => by simp [enterArgs]
  | _ :: _, [] => by simp [enterArgs]

omit [MonadFrame m] in
theorem HooksDefault.leaveResults_eq [LawfulMonad m] (h : HooksDefault d m) :
    ∀ (as : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)),
      (leaveResults as slots vs : m (List (DVal d))) = pure vs
  | as :: ass, slots, ⟨t, x⟩ :: vs => by simp [leaveResults, h.leaveResult, h.leaveResults_eq ass _ vs]
  | [], _, _ => by simp [leaveResults]
  | _ :: _, _, [] => by simp [leaveResults]

/-- With the three operations at their defaults, a call whose callee can
be entered runs the callee's body in a frame of its own, as it did before
them. -/
theorem Func.callBody_defaults [LawfulMonad m] (h : HooksDefault d m)
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (hen : g.enter args = .ok (body, genv)) :
    Func.callBody run g args body = inFrame (run g genv body) := by
  have hg : genv = g.bindParams args := Func.enter_env hen
  obtain ⟨os, hos⟩ := h.resultSlots_eq g.resultAttrsAll g.results
  rw [Func.callBody, hos, hg]
  simp only [h.enterArgs_eq, h.leaveResults_eq, ExceptT.lift_pure, pure_bind]
  congr 1
  conv => rhs; rw [← bind_pure (run g (g.bindParams args) body)]
  congr 1
  funext r
  rcases r with _ | ⟨vs, k⟩ <;> rfl

omit [DecidableEq d.Ty] in
/-- With the three operations at their defaults, a tail call gives its
callee its arguments as they are, in a frame that reuses its caller's. -/
theorem Func.tailBody_default [LawfulMonad m] (h : HooksDefault d m)
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)} :
    Func.tailBody run g args body = inTail (run g (g.bindParams args) body) := by
  rw [Func.tailBody, h.enterArgs_eq]
  simp only [ExceptT.lift_pure, pure_bind]

/-- With the three operations at their defaults, a tail call whose callee
can be entered runs the callee's body as a tail call's callee did before
them: in a frame of its own that reuses its caller's, from its entry
environment. -/
theorem Func.tailBody_defaults [LawfulMonad m] (h : HooksDefault d m)
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (hen : g.enter args = .ok (body, genv)) :
    Func.tailBody run g args body = inTail (run g genv body) := by
  have hg : genv = g.bindParams args := Func.enter_env hen
  rw [Func.tailBody, h.enterArgs_eq, hg]
  simp only [ExceptT.lift_pure, pure_bind]

end Koan
