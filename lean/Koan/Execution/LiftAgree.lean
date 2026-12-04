import Koan.Execution.MemoryState
import Koan.Memory.FrameLaws

/-!
# Computations that keep the memories

A run with memory of a dialect whose ops touch no memory keeps the
memories it starts from (the next section). The frame effect is where
that needs care: a call enters a frame and leaves it, which changes
nothing, but a tail call's callee leaves its caller's frame and enters an
empty one after it (ADR-2026-11-09-1553), which changes nothing only when
the caller's frame holds no allocation. A run that allocates nothing
starts each function with an empty frame, and keeps it so.

So this section relates a computation of the interpreter in the state
layer to one in the set monad, from the memories of which a predicate
holds. The two _agree_ there when, from each such memories, the first ends
as the second does and keeps the memories. Agreement goes through `bind`,
since the memories stay as they were, and through a call's frame, from any
memories. From _settled_ memories, those inside a call whose innermost
frame holds no allocation, which leaving the frame and entering a fresh
one leaves as they are, it goes through a tail call's callee too. Entering
a call settles the memories.
-/

namespace Koan

open Memory

variable {N : Type} [DecidableEq N] {unit : N → Nat}

/-- The memories are settled: inside a call, with no allocation in the
innermost frame, so that leaving the frame and entering a fresh one leaves
them as they are. -/
def Memory.Memories.Settled (S : Memories N unit) : Prop := S.exit.enter = S

/-- Entering a call settles the memories. -/
theorem Memory.Memories.settled_enter (S : Memories N unit) : S.enter.Settled := by
  show S.enter.exit.enter = S.enter
  rw [Memories.exit_enter]

/-- The computation `x` of the interpreter in the state layer agrees with
`y` in the set monad from the memories of which `P` holds: from each, `x`
ends as `y` does, and keeps the memories. -/
def Agrees {α : Type} (P : Memories N unit → Prop)
    (x : ExceptT Stuck (StateT (Memories N unit) SetM) α) (y : ExceptT Stuck SetM α) : Prop :=
  ∀ S, P S → x.run.run S = (fun r => (r, S)) <$> y.run

variable {P : Memories N unit → Prop} {α β : Type}

omit [DecidableEq N] in
/-- The lift of a computation of the set monad agrees with it. -/
theorem Agrees.lift (y : SetM α) :
    Agrees P (ExceptT.lift (StateT.lift y) : ExceptT Stuck (StateT (Memories N unit) SetM) α)
      (ExceptT.lift y) := by
  intro S _
  simp only [ExceptT.run_lift, map_eq_pure_bind, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    bind_assoc, pure_bind]

omit [DecidableEq N] in
/-- A computation that returns at once agrees with itself. -/
theorem Agrees.pure (a : α) :
    Agrees P (pure a : ExceptT Stuck (StateT (Memories N unit) SetM) α) (pure a) := by
  intro S _
  simp only [ExceptT.run_pure, StateT.run_pure, map_pure]

omit [DecidableEq N] in
/-- A computation that cannot touch the memories agrees with itself. -/
theorem Agrees.ofExcept (e : Except Stuck α) :
    Agrees P (liftExcept e : ExceptT Stuck (StateT (Memories N unit) SetM) α) (liftExcept e) := by
  intro S _
  cases e with
  | error e =>
    simp only [liftExcept, StateT.run_pure, map_pure, throw, throwThe, MonadExceptOf.throw,
      ExceptT.mk, ExceptT.run]
  | ok a => exact Agrees.pure a S ‹_›

omit [DecidableEq N] in
/-- `x >>= k` agrees with `y >>= k'` when `x` agrees with `y` and each
`k a` with `k' a`: `x` keeps the memories, so `k a` starts from them. -/
theorem Agrees.bind {x : ExceptT Stuck (StateT (Memories N unit) SetM) α}
    {y : ExceptT Stuck SetM α} {k : α → ExceptT Stuck (StateT (Memories N unit) SetM) β}
    {k' : α → ExceptT Stuck SetM β} (hx : Agrees P x y) (hk : ∀ a, Agrees P (k a) (k' a)) :
    Agrees P (x >>= k) (y >>= k') := by
  intro S hS
  simp only [ExceptT.run_bind, StateT.run_bind, hx S hS, map_eq_pure_bind, bind_assoc,
    pure_bind]
  apply bind_congr
  intro r
  cases r with
  | error e => simp only [StateT.run_pure, pure_bind]
  | ok a => rw [hk a S hS, map_eq_pure_bind]

/-- A call's frame agrees from any memories, when its computation agrees
from settled ones: entering the frame settles the memories, and leaving it
returns to them. -/
theorem Agrees.inFrame {x : ExceptT Stuck (StateT (Memories N unit) SetM) α}
    {y : ExceptT Stuck SetM α} (hx : Agrees Memories.Settled x y) :
    Agrees P (inFrame x) (inFrame y) := by
  intro S _
  show (fun r => (r.1, r.2.exit)) <$> x.run.run S.enter = _
  rw [hx S.enter (Memories.settled_enter S), inFrame_setM, Functor.map_map]
  simp only [Memories.exit_enter]

/-- A tail call's callee agrees from settled memories, when its
computation does: leaving the caller's frame and entering a fresh one
leaves them as they are. -/
theorem Agrees.inTail {x : ExceptT Stuck (StateT (Memories N unit) SetM) α}
    {y : ExceptT Stuck SetM α} (hx : Agrees Memories.Settled x y) :
    Agrees Memories.Settled (inTail x) (inTail y) := by
  intro S hS
  show (fun r => (r.1, r.2.exit.enter)) <$> x.run.run S.exit.enter = _
  have hS' : S.exit.enter = S := hS
  rw [hS', hx S hS, inTail_setM, Functor.map_map]
  simp only [hS']

end Koan
