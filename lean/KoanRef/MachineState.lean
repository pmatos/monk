import KoanRef.BindingsSteps
import KoanRef.RunAt

/-!
The states of the machine that `koan-ref` runs (`KoanRef.Machine`): the
point of the run that the function that runs has reached (`Cur`), and the
functions that wait for it (`Wait`), each with the places of its call's
results and, when a koan op called it, the caller that resumes
(`Frame`). Each state is a case of `Func.runOps`'s definition, or one of
the steps of `Func.callWith` and `Func.tailBody` that run the dialect's
places of a signature (#53's stage 3d-3): the call's result slots
(`Cur.slot`), the callee's arguments (`Cur.arg`), and the call's results
(`Cur.leave`).
-/

namespace KoanRef.Machine

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {ε σ : Type}

/-- A caller that waits for its callee: the call `o` to `@s` of the
function `f`, in the environment `env`, with the ops `os` after it and `n`
steps left after the call's own step. -/
structure Frame (d : Dialect) [TyDenote d.Ty] where
  n : Nat
  f : Func d
  env : Bindings d
  o : Operation d
  os : List (Operation d)
  s : Name

/-- A function that has started and not returned yet, seen from what waits
for it: the attributes `res` and the slots `slots` of the results of the
call that started it, which a chain of tail calls keeps, and the caller,
when a koan op made the call. The run's first function and a callback that
a world makes have none. -/
structure Wait (d : Dialect) [TyDenote d.Ty] where
  caller : Option (Frame d)
  res : List (List Attr)
  slots : List (Option (DVal d))

/-- What the function that runs has left to do, with the run's state, of
type `σ`: the memories of the run. -/
inductive Cur (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (ε σ : Type) where
  /-- Run the ops `os` of a block of `f`, with `n` steps, from the state
  `S`. -/
  | ops (n : Nat) (f : Func d) (env : Bindings d) (os : List (Operation d)) (S : σ)
  /-- The op `o`, which is not a terminator and calls no function, gives
  its results and the state after it by the tree `t`; then the ops `os`
  run. -/
  | den (n : Nat) (f : Func d) (env : Bindings d) (o : Operation d) (os : List (Operation d))
      (t : ChoiceTree ε (HVector toType (returnTypes o.op) × σ))
  /-- The terminator `o`, on the operands `args`, goes where the tree `t`
  says, with the state after it. -/
  | ex (n : Nat) (f : Func d) (env : Bindings d) (o : Operation d)
      (args : HVector toType (sig o.op)) (t : ChoiceTree ε (Exit × σ))
  /-- The rule of the op `o`, on the operands `args`, picks its callee by the
  tree `t`, with the state after it (#48); then the op calls it on the
  operands but the first. -/
  | pk (n : Nat) (f : Func d) (env : Bindings d) (o : Operation d) (os : List (Operation d))
      (args : HVector toType (sig o.op)) (t : ChoiceTree ε (Name × σ))
  /-- The op `o` calls `@s` on the arguments `cargs`, with `n` steps left for
  the callee, from the state `S`; then the ops `os` run. -/
  | call (n : Nat) (f : Func d) (env : Bindings d) (o : Operation d) (os : List (Operation d))
      (s : Name) {ts : List d.Ty} (cargs : HVector toType ts) (S : σ)
  /-- The function returns `vs` and leaves `k` steps, in the state `S`. -/
  | ret (vs : List (DVal d)) (k : Nat) (S : σ)
  /-- A tail call of `f` calls `@s` on the arguments `cargs`, with `n` steps
  left for the callee, from the state `S`, in `f`'s place. -/
  | tail (n : Nat) (f : Func d) (s : Name) {ts : List d.Ty} (cargs : HVector toType ts) (S : σ)
  /-- The rule of a tail call of `f` picks its callee by the tree `t`, with
  the state after it (#48); then it tail-calls it on the operands but the
  first, `cargs`. -/
  | tpk (n : Nat) (f : Func d) {ts : List d.Ty} (cargs : HVector toType ts)
      (t : ChoiceTree ε (Name × σ))
  /-- A call of `g`, whose entry block's ops are `body`, on the arguments
  `args`, from `caller` if a koan op makes it, makes its results' slots by
  the tree `t`, with the state after it; then `g` starts with `n` steps in
  a frame of its own. -/
  | slot (caller : Option (Frame d)) (n : Nat) (g : Func d) (body : List (Operation d))
      (args : List (DVal d)) (t : ChoiceTree ε (List (Option (DVal d)) × σ))
  /-- In its frame, `g` receives its arguments by the tree `t`, with the
  state after it; then the ops `body` run with `n` steps. -/
  | arg (n : Nat) (g : Func d) (body : List (Operation d)) (t : ChoiceTree ε (List (DVal d) × σ))
  /-- The call that `w` waits on gives its results by the tree `t`, with the
  state after it, in its callee's frame, and leaves `k` steps; then the
  frame is left and the caller, if any, resumes. -/
  | leave (w : Wait d) (k : Nat) (t : ChoiceTree ε (List (DVal d) × σ))

/-- How a path of a run ends, where a return is seen as a value of type `R`:
by default its values. -/
abbrev Leaf (d : Dialect) [TyDenote d.Ty] (ε : Type) (R : Type := List (DVal d)) :=
  ChoiceTree.Leaf ε (Except Stuck (Result R))

/-- Where the machine stops: at the end of a path, or at a choice of `w`
bits, with the state that the run goes on from for each value. -/
inductive Stop (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (ε σ R : Type) where
  | leaf (l : Leaf d ε R)
  | choose (w : Nat) (c : ChoiceKind) (k : BitVec w → Cur d ε σ × List (Wait d))

/-- A measure of a state, which each step of the machine lowers when it
counts the functions that wait twice. -/
def Cur.rank : Cur d ε σ → Nat
  | .ops n .. => 8 * n + 1
  | .arg n .. => 8 * n + 2
  | .ret _ k _ => 8 * k + 3
  | .leave _ k _ => 8 * k + 4
  | .slot _ n .. => 8 * n + 5
  | .call n .. | .tail n .. => 8 * n + 6
  | .den n .. | .ex n .. | .pk n .. | .tpk n .. => 8 * n + 8

/-- The measure of a state and the functions that wait for it. -/
def Cur.weight (c : Cur d ε σ) (st : List (Wait d)) : Nat := c.rank + 2 * st.length

/-- Where a path stops before it has a world. An external call saves its
caller and the arguments passed to the world, so a scripted execution can
resume the exact instruction after the response. -/
inductive Pause (d : Dialect) [TyDenote d.Ty] [DialectSignature d] (ε σ R : Type) (select : d.Op → Bool := fun _ => false) where
  | stopped (stop : Stop d ε σ R)
  | external (caller : Frame d) (args : List (DVal d)) (state : σ) (stack : List (Wait d))
  | operation (n : Nat) (f : Func d) (env : Bindings d) (o : Operation d) (os : List (Operation d))
      (args : HVector toType (sig o.op)) (state : σ) (stack : List (Wait d)) (selected : select o.op = true)

variable {R : Type}

/-- At a declaration a run with no world reaches the stand-in UB. -/
def Pause.withoutWorld : Pause d ε σ R → Stop d ε σ R
  | .stopped stop => stop
  | .external .. => .leaf (.ub extCallUB)
  | .operation _ _ _ _ _ _ _ _ h => nomatch h

end KoanRef.Machine
