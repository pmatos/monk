import Koan.Execution.Monotone

/-!
# Mapping what a run returns

A run's return carries a value and the steps it leaves. Mapping the value
by a function keeps the steps, so it keeps the two facts on which fuel
monotonicity rests: a bound on the steps a run leaves, and one run being
ahead of another. The runs with memory map the memories that a return
carries, for one as a call's frame is left, and these carry the two facts
across.
-/

namespace Koan

open SetM

variable {α β : Type}

/-- The run's return with its value mapped by `F`, and the same steps
left. -/
def Result.mapVal (F : α → β) : Result (α × Nat) → Result (β × Nat)
  | .ret (a, k) => .ret (F a, k)
  | .fuelExhausted => .fuelExhausted

/-- A path of `f <$> s` ends with `f` of a result of `s`, or where `s` ends
with an error or with UB. -/
theorem SetM.run_map {ε : Type} (f : α → β) (s : ExceptT ε SetM α) (e : Ev (Except ε β)) :
    (f <$> s).run e ↔ (∃ a, s.run (.ok (.ok a)) ∧ e = .ok (.ok (f a))) ∨
      (∃ er, s.run (.ok (.error er)) ∧ e = .ok (.error er)) ∨ (∃ r, s.run (.ub r) ∧ e = .ub r) := by
  rw [map_eq_pure_bind, run_bind]
  constructor
  · rintro (⟨a, ha, he⟩ | h | h)
    · exact .inl ⟨a, ha, (run_pure _ _).1 he⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (⟨a, ha, rfl⟩ | h | h)
    · exact .inl ⟨a, ha, rfl⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- Mapping what a run returns keeps the steps it leaves. -/
theorem LeavesAtMost.mapVal {n : Nat} (F : α → β) {s : ExceptT Stuck SetM (Result (α × Nat))}
    (h : LeavesAtMost n s) : LeavesAtMost n (Result.mapVal F <$> s) := by
  intro a k hk
  rcases (SetM.run_map _ s _).1 hk with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · match r, hr, he with
    | .ret (a', k'), hr, he => cases he; exact h a' k hr
    | .fuelExhausted, _, he => cases he
  · cases he
  · cases he

/-- Mapping what two runs return keeps one ahead of the other. -/
theorem Ahead.mapVal {j : Nat} (F : α → β) {s t : ExceptT Stuck SetM (Result (α × Nat))}
    (h : Ahead j s t) : Ahead j (Result.mapVal F <$> s) (Result.mapVal F <$> t) where
  up_ret a k hs := by
    rcases (SetM.run_map _ s _).1 hs with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · match r, hr, he with
      | .ret (a', k'), hr, he =>
        cases he
        exact (SetM.run_map _ t _).2 (.inl ⟨_, h.up_ret a' k hr, rfl⟩)
      | .fuelExhausted, _, he => cases he
    · cases he
    · cases he
  up_ub r hs := by
    rcases (SetM.run_map _ s _).1 hs with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨r', hr, he⟩
    · cases he
    · cases he
    · cases he
      exact (SetM.run_map _ t _).2 (.inr (.inr ⟨_, h.up_ub _ hr, rfl⟩))
  down_ret a k ht := by
    rcases (SetM.run_map _ t _).1 ht with ⟨r, hr, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
    · match r, hr, he with
      | .ret (a', k'), hr, he =>
        cases he
        rcases h.down_ret a' k hr with ⟨hj, hs⟩ | hs
        · exact .inl ⟨hj, (SetM.run_map _ s _).2 (.inl ⟨_, hs, rfl⟩)⟩
        · exact .inr ((SetM.run_map _ s _).2 (.inl ⟨_, hs, rfl⟩))
      | .fuelExhausted, _, he => cases he
    · cases he
    · cases he
  down_ub r ht := by
    rcases (SetM.run_map _ t _).1 ht with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨r', hr, he⟩
    · cases he
    · cases he
    · cases he
      rcases h.down_ub _ hr with hs | hs
      · exact .inl ((SetM.run_map _ s _).2 (.inr (.inr ⟨_, hs, rfl⟩)))
      · exact .inr ((SetM.run_map _ s _).2 (.inl ⟨_, hs, rfl⟩))

end Koan
