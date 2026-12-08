import Koan.Execution.CallbackMoveFinite

/-!
# Finitely many completed steps of a waiting declaration

A declaration's exchange answers the world's callback and runs its body.
`CompletedStep` is one such step at a given body fuel: the configuration's
call (`CCfg.Calls`) and the body's return (`enter_finite`'s outcomes). The
steps of a configuration at a fixed fuel are finitely many
(`completed_steps_finite`), and so are those at the two fuels of a short
move (`completed_steps_finite_one`), which is the `One` case of the
branch selection.

This is the first piece of the exact-fuel branch engine: the selection and
the `TGood` transfer use these lists.
-/

namespace Koan.CallInteraction

open Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  {E Ans N : Type} [DecidableEq N] {w : N → Nat}
  [DialectDenote d (TraceM (Step (Act E Ans)) (TraceState N w))]
  {respond : Respond d (TraceM (Step (Act E Ans)) (TraceState N w))} {M : Module d}

/-- A completed step of a waiting declaration at the body fuel `U`: the
configuration calls a function, its body returns at `U` from the response's
state, and the trace agrees with the answer stream. -/
def CompletedStep (respond : Respond d (TraceM (Step (Act E Ans)) (TraceState N w)))
    (M : Module d) (c : CCfg d N w) (ans : Nat → Option Ans) (U : Nat)
    (p : List (DVal d) × Nat × List (Step (Act E Ans)) × TraceState N w) : Prop :=
  ∃ κ : Nat × List (Step (Act E Ans)) × TraceState N w × Func d × List (DVal d),
    (c.Calls respond M κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 κ.2.2.2.2 ∧
      Act.Agrees ans (Step.actsOf κ.2.1)) ∧
    ((enter respond M U κ.2.2.2.1 κ.2.2.2.2).run κ.2.2.1
      (.ok (.ok (.ret (p.1, p.2.1)), p.2.2.1, p.2.2.2)) ∧
      Act.Agrees (fun i => ans ((Step.actsOf κ.2.1).length + i)) (Step.actsOf p.2.2.1))

/-- The values of a body outcome, with the traced state and trace it ends
at; a body that runs out of fuel contributes a placeholder. -/
def CompletedStep.outcome
    (a : Result (List (DVal d) × Nat) × List (Step (Act E Ans)) × TraceState N w) :
    List (DVal d) × Nat × List (Step (Act E Ans)) × TraceState N w :=
  match a.1 with
  | .ret (vs, k) => (vs, k, a.2.1, a.2.2)
  | .fuelExhausted => ([], 0, a.2.1, a.2.2)

/-- At a fixed body fuel, a configuration has finitely many completed
steps, given the world's answers. -/
theorem completed_steps_finite (hfin : Finite respond) (c : CCfg d N w)
    (ans : Nat → Option Ans) (U : Nat) :
    Listed fun p : List (DVal d) × Nat × List (Step (Act E Ans)) × TraceState N w =>
      CompletedStep respond M c ans U p := by
  refine (CCfg.calls_finite (M := M) hfin c ans).bind (R := fun κ (p : List (DVal d) × Nat × List (Step (Act E Ans)) × TraceState N w) =>
    ((enter respond M U κ.2.2.2.1 κ.2.2.2.2).run κ.2.2.1
      (.ok (.ok (.ret (p.1, p.2.1)), p.2.2.1, p.2.2.2)) ∧
      Act.Agrees (fun i => ans ((Step.actsOf κ.2.1).length + i)) (Step.actsOf p.2.2.1)))
    fun κ _ => ?_
  obtain ⟨L, hL⟩ := enter_finite (M := M) hfin U κ.2.2.2.1 κ.2.2.2.2 κ.2.2.1
    (fun i => ans ((Step.actsOf κ.2.1).length + i))
  refine ⟨L.map CompletedStep.outcome, ?_⟩
  rintro ⟨vs, k, u, s⟩ ⟨hrun, hag⟩
  exact List.mem_map.2 ⟨(.ret (vs, k), u, s), hL _ _ _ hrun hag, rfl⟩

/-- A configuration has finitely many completed steps of at most two body
steps of fuel: the `One` case of the branch selection. -/
theorem completed_steps_finite_one (hfin : Finite respond) (c : CCfg d N w)
    (ans : Nat → Option Ans) :
    Listed fun p : List (DVal d) × Nat × List (Step (Act E Ans)) × TraceState N w =>
      ∃ U, U < 2 ∧ CompletedStep respond M c ans U p := by
  refine (Listed.bind (P := fun U : Nat => U < 2) ⟨[0, 1], ?_⟩
    (fun U _ => completed_steps_finite (M := M) hfin c ans U))
  intro U hU
  have h : U = 0 ∨ U = 1 := by omega
  rcases h with rfl | rfl <;> simp

end Koan.CallInteraction
