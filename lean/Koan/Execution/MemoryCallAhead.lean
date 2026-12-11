import Koan.Execution.StatePaths
import Koan.Execution.MemoryRuns
import Koan.Execution.ResultMap

/-!
# A call with memory, from given memories

The steps of a call with memory, read from given memories, on which the
proof that runs with memory are fuel-monotone rests
(`Koan.Execution.MemoryMonotone`). A run of ops goes on from the memories
that the computation before it ended with. A call runs its callee in a
new frame and leaves it on each return. What a call does at the places of
its callee's signature takes no fuel: the slots of its results are made
from the caller's memories before the frame is entered, and the callee
receives its arguments and gives its results inside it. Those steps are
the same with more fuel as with less, so a call with more fuel is ahead of
it when its callee's body is.
-/

namespace Koan

open SetM Memory

variable {σ α β γ : Type}

/-- A sequence whose first computation is a run of ops: what follows sees
its return with the memories it ended with, and a run out of fuel stops it,
when what follows is out of fuel on such a run. -/
theorem fromState_bind_result {x : ExceptT Stuck (StateT σ SetM) (Result (β × Nat))}
    {K : Result (β × Nat) × σ → ExceptT Stuck SetM (Result (γ × Nat))}
    (hK : ∀ S', K (.fuelExhausted, S') = pure .fuelExhausted) (S : σ) :
    (fromState x S >>= K) =
      runFrom x S >>= fun r => match r with
        | .ret ((b, S'), k) => K (.ret (b, k), S')
        | .fuelExhausted => pure .fuelExhausted := by
  simp only [runFrom, bind_map_left]
  refine congrArg (fromState x S >>= ·) (funext fun p => ?_)
  obtain ⟨r, S'⟩ := p
  cases r with
  | ret p => rfl
  | fuelExhausted => exact hK S'

/-- A computation of the layer, then a run of ops that runs out of fuel
when the computation does: from `S`, the computation's run of ops, and,
on each return, the rest from the memories that it ended with. -/
theorem runFrom_bind_result {x : ExceptT Stuck (StateT σ SetM) (Result (β × Nat))}
    {g : Result (β × Nat) → ExceptT Stuck (StateT σ SetM) (Result (γ × Nat))}
    (hg : g .fuelExhausted = pure .fuelExhausted) (S : σ) :
    runFrom (x >>= g) S =
      runFrom x S >>= fun r => match r with
        | .ret ((b, S'), k) => runFrom (g (.ret (b, k))) S'
        | .fuelExhausted => pure .fuelExhausted := by
  rw [runFrom_bind]
  exact fromState_bind_result (K := fun p => runFrom (g p.1) p.2)
    (fun S' => by rw [hg]; exact runFrom_exhausted S') S

section

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]

/-- A run of ops in a call's frame, from `S`, runs from `S` with a new frame
entered, and leaves the frame on each return. -/
theorem runFrom_inFrame (x : ExceptT Stuck (StateT (Memories Mem unit) SetM) (Result (α × Nat)))
    (S : Memories Mem unit) :
    runFrom (inFrame x) S = Result.mapVal (fun p : α × Memories Mem unit => (p.1, p.2.exit)) <$>
      runFrom x S.enter := by
  simp only [runFrom, fromState_inFrame, Functor.map_map]
  refine congrArg (· <$> fromState x S.enter) (funext fun p => ?_)
  obtain ⟨r, S'⟩ := p
  cases r <;> rfl

/-- A tail call's callee, from `S`, runs from `S` with the caller's frame
left and a fresh one entered, which it keeps. -/
theorem runFrom_inTail (x : ExceptT Stuck (StateT (Memories Mem unit) SetM) (Result (α × Nat)))
    (S : Memories Mem unit) : runFrom (inTail x) S = runFrom x S.exit.enter := rfl

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d (StateT (Memories Mem unit) SetM)]
  {run run' : Func d → Env d → List (Operation d) →
    ExceptT Stuck (StateT (Memories Mem unit) SetM) (Result (List (DVal d) × Nat))}
  {g : Func d} {args : List (DVal d)} {body : List (Operation d)}

/-- What a call does once its callee is entered leaves at most `n` steps,
from any memories, when its callee's body does. -/
theorem LeavesAtMost.runFrom_callBody {n : Nat}
    (h : ∀ g env os S, LeavesAtMost n (runFrom (run g env os) S)) (S : Memories Mem unit) :
    LeavesAtMost n (runFrom (Func.callBody run g args body) S) := by
  rw [Func.callBody, runFrom_bind]
  refine LeavesAtMost.bind fun _ _ => ?_
  rw [runFrom_inFrame]
  refine LeavesAtMost.mapVal _ ?_
  rw [runFrom_bind]
  refine LeavesAtMost.bind fun _ _ => ?_
  rw [runFrom_bind_result ?_]
  · refine LeavesAtMost.bind fun r hr => ?_
    match r, hr with
    | .fuelExhausted, _ => exact LeavesAtMost.exhausted
    | .ret ((_, _), k), hr =>
      simp only [runFrom_bind, runFrom_ret]
      exact LeavesAtMost.bind fun _ _ => LeavesAtMost.ret (h _ _ _ _ _ k hr)
  · rfl

/-- What a call does once its callee is entered, from any memories, whose
callee's body with more fuel is ahead from any memories, is ahead: the
slots of its results, and what the callee receives and gives, take no
fuel. -/
theorem Ahead.runFrom_callBody {j n : Nat}
    (h : ∀ g env os S, Ahead j (runFrom (run g env os) S) (runFrom (run' g env os) S))
    (hl : ∀ g env os S, LeavesAtMost n (runFrom (run g env os) S)) (S : Memories Mem unit) :
    Ahead j (runFrom (Func.callBody run g args body) S)
      (runFrom (Func.callBody run' g args body) S) := by
  rw [Func.callBody, Func.callBody, runFrom_bind, runFrom_bind]
  refine Ahead.bind fun _ _ => ?_
  rw [runFrom_inFrame, runFrom_inFrame]
  refine Ahead.mapVal _ ?_
  rw [runFrom_bind, runFrom_bind]
  refine Ahead.bind fun _ _ => ?_
  rw [runFrom_bind_result ?_, runFrom_bind_result ?_]
  · refine Ahead.bindRun (h _ _ _ _) (hl _ _ _ _) rfl rfl fun _ _ _ => ?_
    simp only [runFrom_bind, runFrom_ret]
    exact Ahead.bind fun _ _ => Ahead.ret
  all_goals rfl

omit [DecidableEq d.Ty] in
/-- What a tail call does leaves at most `n` steps, from any memories,
when its callee's body does: the places of its arguments take no fuel. -/
theorem LeavesAtMost.runFrom_tailBody {n : Nat}
    (h : ∀ g env os S, LeavesAtMost n (runFrom (run g env os) S)) (S : Memories Mem unit) :
    LeavesAtMost n (runFrom (Func.tailBody run g args body) S) := by
  rw [Func.tailBody, runFrom_inTail, runFrom_bind]
  exact LeavesAtMost.bind fun _ _ => h _ _ _ _

omit [DecidableEq d.Ty] in
/-- What a tail call does, from any memories, whose callee's body with
more fuel is ahead from any memories, is ahead: the places of its
arguments take no fuel. -/
theorem Ahead.runFrom_tailBody {j : Nat}
    (h : ∀ g env os S, Ahead j (runFrom (run g env os) S) (runFrom (run' g env os) S))
    (S : Memories Mem unit) :
    Ahead j (runFrom (Func.tailBody run g args body) S)
      (runFrom (Func.tailBody run' g args body) S) := by
  rw [Func.tailBody, Func.tailBody, runFrom_inTail, runFrom_inTail, runFrom_bind, runFrom_bind]
  exact Ahead.bind fun _ _ => h _ _ _ _

/-- A call, then what its caller does with the result, from the same
memories: when the callee's body with more fuel is ahead of it from any
memories, and so is what the caller does with a return that leaves `j`
more steps, from the memories it ends with, so is the whole, whether or
not the callee can be entered. A callee that runs out of fuel ends its
caller so. -/
theorem Ahead.bindCallWith {j n : Nat}
    {K L : Result (List (DVal d) × Nat) × Memories Mem unit → ExceptT Stuck SetM (Result (γ × Nat))}
    (hxy : ∀ g env os S, Ahead j (runFrom (run g env os) S) (runFrom (run' g env os) S))
    (hx : ∀ g env os S, LeavesAtMost n (runFrom (run g env os) S))
    (hK : ∀ S', K (.fuelExhausted, S') = pure .fuelExhausted)
    (hL : ∀ S', L (.fuelExhausted, S') = pure .fuelExhausted)
    (hKL : ∀ b k S', k ≤ n → Ahead j (K (.ret (b, k), S')) (L (.ret (b, k + j), S')))
    (S : Memories Mem unit) :
    Ahead j (fromState (Func.callWith run g args) S >>= K)
      (fromState (Func.callWith run' g args) S >>= L) := by
  cases hen : g.enter args with
  | ok p =>
    rw [Func.callWith_ok hen, Func.callWith_ok hen, fromState_bind_result hK,
      fromState_bind_result hL]
    exact Ahead.bindRun (Ahead.runFrom_callBody hxy hx S) (LeavesAtMost.runFrom_callBody hx S) rfl
      rfl fun ⟨b, S'⟩ k hk => hKL b k S' hk
  | error st =>
    rw [Func.callWith_error hen, Func.callWith_error hen, fromState_liftExcept]
    simp only [Functor.map, Except.map, liftExcept_error_bind]
    exact Ahead.of_error

end

end Koan
