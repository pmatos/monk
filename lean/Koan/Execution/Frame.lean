import Koan.Execution.Behaviour

/-!
# The frame effect

The interpreter runs every function in a frame of its own: it enters a
frame when the function starts and leaves it when the function returns.
What a frame does is the monad's, the _frame effect_ below, so the
interpreter knows nothing of memory (ADR-2026-10-29-2016). In a monad with
memory, leaving a call's frame frees the stack allocations that the call
made (ADR-2026-11-09-1548, the section on the memories of a run). An op
never asks for the frame effect: it is the interpreter's hook.

A proper tail call runs its callee in its caller's place
(ADR-2026-11-09-1553). The effect's second operation, `tail x`, runs `x` so:
it leaves the frame of the call that runs, which frees the stack
allocations that the call made, and runs `x` in a frame of its own, which
it keeps. The frame of the call that began the chain of tail calls is left
by that call, after the places of its results have run on what the last
callee returns, so that a result's place still sees the last callee's
stack allocations (#53's stage 3b, ruled on #260). While `x` runs, its
frame stands where the caller's stood, so a chain of tail calls keeps the
frame depth of its first caller, the number of calls that have not
returned (`Koan.Memory.Frames`).

A monad with no memory has frames all the same: running a call in a frame
is then running the call, and so is running a tail call's callee. The set monad is such a monad, and so is the tree of choices, so
their runs are the runs of M0.
-/

namespace Koan

/-- The frame effect: `frame x` runs `x` as the run of one call, which
enters a frame before it and leaves the frame after it; `tail x` runs `x`
as the callee of a tail call, in the place of the call that runs. -/
class MonadFrame (m : Type → Type) where
  frame : {α : Type} → m α → m α
  tail : {α : Type} → m α → m α

/-- The set monad has no memory, so a frame is the computation itself, and
so is a tail call's callee. -/
instance : MonadFrame SetM := ⟨fun x => x, fun x => x⟩

/-- A computation of the interpreter, which may also end stuck, run as one
call's frame. -/
def inFrame {ε α : Type} {m : Type → Type} [MonadFrame m] (x : ExceptT ε m α) : ExceptT ε m α :=
  ExceptT.mk (MonadFrame.frame x.run)

/-- A computation of the interpreter, which may also end stuck, run as the
callee of a tail call, in the place of the call that runs. -/
def inTail {ε α : Type} {m : Type → Type} [MonadFrame m] (x : ExceptT ε m α) : ExceptT ε m α :=
  ExceptT.mk (MonadFrame.tail x.run)

/-- In the set monad, a frame is the computation itself. -/
@[simp] theorem inFrame_setM {ε α : Type} (x : ExceptT ε SetM α) : inFrame x = x := rfl

/-- In the set monad, a tail call's callee is the computation itself. -/
@[simp] theorem inTail_setM {ε α : Type} (x : ExceptT ε SetM α) : inTail x = x := rfl

end Koan
