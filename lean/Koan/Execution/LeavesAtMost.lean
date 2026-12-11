import Koan.Execution.SetRuns
import Koan.Execution.Interpreter

/-!
# A run leaves at most its budget

A run of ops in the set monad, when it returns, gives back the steps of
fuel it leaves. It never gives back more than it was given, whatever its
ops do: the interpreter alone counts the fuel, and a call hands its callee
the steps its caller has left. So a caller goes on with exactly the steps
its callee leaves. The proof of fuel monotonicity
(`Koan.Execution.Monotone`) rests on this.
-/

namespace Koan

open SetM

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d SetM]

/-- Every return of `s` leaves at most `n` steps. -/
def LeavesAtMost (n : Nat) (s : ExceptT Stuck SetM (Result (α × Nat))) : Prop :=
  ∀ a k, s.run (.ok (.ok (.ret (a, k)))) → k ≤ n

namespace LeavesAtMost

/-- `x >>= g` leaves at most `n` steps when `g` does on each result of `x`. -/
theorem bind {n : Nat} {x : ExceptT Stuck SetM β} {g : β → ExceptT Stuck SetM (Result (α × Nat))}
    (h : ∀ b, x.run (.ok (.ok b)) → LeavesAtMost n (g b)) : LeavesAtMost n (x >>= g) := by
  intro a k hk
  rcases (run_bind x g _).1 hk with ⟨b, hb, hg⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · exact h b hb a k hg
  · cases he
  · cases he

/-- A stuck computation returns nothing. -/
theorem of_stuck {n : Nat} {r : String} : LeavesAtMost n (liftExcept (stuck r) : ExceptT Stuck SetM (Result (α × Nat))) :=
  fun _ _ hk => nomatch (run_liftExcept _ _).1 hk

/-- A run that runs out of fuel returns nothing. -/
theorem exhausted {n : Nat} : LeavesAtMost n (pure .fuelExhausted : ExceptT Stuck SetM (Result (α × Nat))) :=
  fun _ _ hk => nomatch (run_pure _ _).1 hk

/-- A return that leaves `k ≤ n` steps leaves at most `n`. -/
theorem ret {n k : Nat} {a : α} (h : k ≤ n) : LeavesAtMost n (pure (.ret (a, k)) : ExceptT Stuck SetM (Result (α × Nat))) :=
  fun _ _ hk => by cases (run_pure _ _).1 hk; exact h

/-- A bound on the steps left holds for every larger bound. -/
theorem mono {n n' : Nat} {s : ExceptT Stuck SetM (Result (α × Nat))} (h : n ≤ n') (hs : LeavesAtMost n s) :
    LeavesAtMost n' s :=
  fun a k hk => Nat.le_trans (hs a k hk) h

omit [DialectCall d] in
/-- What a call does once its callee is entered leaves at most `n` steps
when its callee's body does. -/
theorem callBody {n : Nat} {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} (h : ∀ g env os, LeavesAtMost n (run g env os)) :
    LeavesAtMost n (Func.callBody run g args body) := by
  rw [Func.callBody]
  refine bind fun _ _ => ?_
  simp only [inFrame_setM]
  refine bind fun _ _ => bind fun r hr => ?_
  match r, hr with
  | .fuelExhausted, _ => exact exhausted
  | .ret (vs, k), hr => exact bind fun _ _ => ret (h _ _ _ vs k hr)

omit [DialectCall d] [DecidableEq d.Ty] in
/-- What a tail call does leaves at most `n` steps when its callee's body
does: the places take no fuel. -/
theorem tailBody {n : Nat} {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} (h : ∀ g env os, LeavesAtMost n (run g env os)) :
    LeavesAtMost n (Func.tailBody run g args body) := by
  rw [Func.tailBody_setM]
  exact bind fun _ _ => h _ _ _

omit [DialectCall d] in
/-- A call leaves at most `n` steps when its callee's body does. -/
theorem callWith {n : Nat} {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    (h : ∀ g env os, LeavesAtMost n (run g env os)) : LeavesAtMost n (Func.callWith run g args) := by
  rw [Func.callWith]
  exact bind fun _ _ => callBody h

end LeavesAtMost

/-- A run of ops gives back at most the steps of fuel it was given. -/
theorem Func.runOps_left_le (M : Module d) (n : Nat) :
    ∀ (f : Func d) (env : Env d) (os : List (Operation d)),
      LeavesAtMost n (Func.runOps (m := SetM) M n f env os) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env os
    match n, os with
    | 0, _ => simp only [Func.runOps]; exact LeavesAtMost.exhausted
    | _ + 1, [] => simp only [Func.runOps]; exact LeavesAtMost.of_stuck
    | k + 1, o :: os =>
      simp only [Func.runOps]
      all_goals repeat' (first
        | (apply LeavesAtMost.bind; intro _ _)
        | split
        | exact LeavesAtMost.of_stuck
        | exact LeavesAtMost.exhausted
        | exact LeavesAtMost.ret (Nat.le_succ _)
        | exact LeavesAtMost.ret (by omega)
        | exact (LeavesAtMost.tailBody fun _ _ _ => ih _ (by omega) _ _ _).mono (by omega)
        | exact (ih _ (by omega) _ _ _).mono (by omega))

end Koan
