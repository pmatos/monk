import Koan.Execution.RunParts
import Koan.Execution.SetRuns

/-!
# Where a call starts its callee

The interpreter starts a function of the module in one way at each place
that is not a tail call: a call of a fixed or a picked callee, a callback
that a world makes, and the run's first function. `Func.callWith` is that
one way. The arguments are checked against the callee's parameter types,
and the callee's entry block is found, before anything else, so that a
call that is stuck is stuck before any memory changes. The callee then
runs from its entry block, in a frame of its own.

A run theorem that is about calls reasons about `Func.callWith` through
the lemmas of its layer, not through its unfolding, so that what a call
does at the places of its callee's signature (#53) can grow here.
-/

namespace Koan

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] {m : Type → Type} [Monad m]
  [MonadFrame m]

/-- A call of the function `g` of the module on the values `args`, whose
body runs by `run` from its entry block, in the environment that binds
its parameters: the arguments are checked, and then the callee runs in a
frame of its own. -/
@[irreducible] def Func.callWith (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat)))
    (g : Func d) (args : List (DVal d)) : ExceptT Stuck m (Result (List (DVal d) × Nat)) := do
  let (body, genv) ← liftExcept (g.enter args)
  inFrame (run g genv body)

/-- A call whose callee can be entered runs the callee's body in a frame
of its own. -/
theorem Func.callWith_ok [LawfulMonad m] {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck m (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} {genv : Env d} (hen : g.enter args = .ok (body, genv)) :
    Func.callWith run g args = inFrame (run g genv body) := by
  rw [Func.callWith, hen]
  exact pure_bind _ _

omit [MonadFrame m] in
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

/-! # Calls in the set monad -/

section SetM

open SetM

/-- A path of a call goes through the callee's entry, or is stuck where
the callee cannot be entered. -/
theorem Func.callWith_run (run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))) (g : Func d) (args : List (DVal d))
    (e : Ev (Except Stuck (Result (List (DVal d) × Nat)))) :
    (Func.callWith run g args).run e ↔
      (∃ p, g.enter args = .ok p ∧ (run g p.2 p.1).run e) ∨
      (∃ st, g.enter args = .error st ∧ e = .ok (.error st)) := by
  simp only [Func.callWith, inFrame_setM]
  rw [run_bind]
  cases g.enter args with
  | error st =>
    simp only [run_liftExcept]
    constructor
    · rintro (⟨_, h, _⟩ | ⟨_, h, rfl⟩ | ⟨_, h, _⟩) <;> cases h
      exact .inr ⟨_, rfl, rfl⟩
    · rintro (⟨_, h, _⟩ | ⟨_, h, rfl⟩) <;> cases h
      exact .inr (.inl ⟨_, rfl, rfl⟩)
  | ok p =>
    simp only [run_liftExcept]
    constructor
    · rintro (⟨_, h, hr⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> cases h
      exact .inl ⟨_, rfl, hr⟩
    · rintro (⟨_, h, hr⟩ | ⟨_, h, _⟩) <;> cases h
      exact .inl ⟨_, rfl, hr⟩

/-- A path of a call, then `k`, that is not stuck goes through the
callee's entry. -/
theorem Func.callWith_bind_run {β : Type} {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {k : Result (List (DVal d) × Nat) → ExceptT Stuck SetM β} {e : Ev (Except Stuck β)}
    (hne : Ev.NotStuck e) :
    (Func.callWith run g args >>= k).run e ↔
      ∃ p, g.enter args = .ok p ∧ (run g p.2 p.1 >>= k).run e := by
  cases hen : g.enter args with
  | error st =>
    rw [run_bind]
    constructor
    · rintro (⟨_, h, _⟩ | ⟨er, h, rfl⟩ | ⟨_, h, _⟩) <;>
        rcases (Func.callWith_run _ _ _ _).1 h with ⟨_, hp, _⟩ | ⟨_, _, he⟩
      all_goals first
        | exact absurd rfl (hne er)
        | (rw [hen] at hp; cases hp)
        | cases he
    · rintro ⟨_, hp, _⟩
      cases hp
  | ok p =>
    have hc : ∀ e', (Func.callWith run g args).run e' ↔ (run g p.2 p.1).run e' := fun e' => by
      rw [Func.callWith_run, hen]
      constructor
      · rintro (⟨_, h, hr⟩ | ⟨_, h, _⟩) <;> cases h
        exact hr
      · intro hr
        exact .inl ⟨_, rfl, hr⟩
    simp only [Except.ok.injEq, exists_eq_left']
    rw [run_bind, run_bind]
    simp only [hc]

/-- In the set monad, a call whose callee can be entered is the run of
its body. -/
theorem Func.callWith_setM_ok {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} {genv : Env d} (hen : g.enter args = .ok (body, genv)) :
    Func.callWith run g args = run g genv body :=
  ExceptT.ext (funext fun e => propext (by
    rw [Func.callWith_run, hen]
    constructor
    · rintro (⟨_, h, hr⟩ | ⟨_, h, _⟩) <;> cases h
      exact hr
    · intro hr
      exact .inl ⟨_, rfl, hr⟩))

end SetM

end Koan
