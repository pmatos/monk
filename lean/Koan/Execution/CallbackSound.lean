import Koan.Execution.ExternalCallPlaces
import Koan.Execution.Callback
import Koan.Execution.ScriptTreeRuns

namespace Koan.Script.Sound

variable {d : Dialect} [TyDenote d.Ty] {A N W ε : Type} [DecidableEq N] {w : N → Nat}
  {fits : W → A → Prop}

abbrev Scripts (A N W ε : Type) (w : N → Nat) := M A (TraceState N w) W ε
abbrev Traces (A N : Type) (w : N → Nat) := TraceM A (TraceState N w)

omit [DecidableEq N] in
/-- Sound responses and sound callback bodies compose for any number of
callbacks. Faults and exhaustion keep their nested prefixes. -/
theorem exchange (sx : CallBoundary d → Scripts A N W ε w (CallResponse d))
    (tx : CallBoundary d → Traces A N w (CallResponse d))
    (response : ∀ phase, Sound fits (sx phase) (tx phase))
    (bound : Nat)
    (se : (n : Nat) → n ≤ bound → Func d → List (DVal d) → BodyResult d (Scripts A N W ε w))
    (te : (n : Nat) → n ≤ bound → Func d → List (DVal d) → BodyResult d (Traces A N w))
    (entry : ∀ n h f vs, ExceptPath fits (se n h f vs) (te n h f vs)) :
    ∀ n h phase, ExceptPath fits (CallInteraction.exchange sx bound se n h phase)
      (CallInteraction.exchange tx bound te n h phase) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h phase
    rw [CallInteraction.exchange.eq_def, CallInteraction.exchange.eq_def (respond := tx)]
    apply bindExcept (liftExceptT (response _))
    intro transfer
    cases transfer with
    | finish vs => exact pureExcept _
    | invoke f vs =>
      apply bindExcept (entry _ _ _ _)
      rintro (⟨ret,k⟩ | _)
      · cases n with
        | zero => exact pureExcept _
        | succ k' => exact ih _ (by omega) _ _
      · exact pureExcept _

variable [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (Scripts A N W ε w)] [DialectDenote d (Traces A N w)]

/-- The shared function interpreter follows actual requested callbacks
in its module, spending their steps from the same budget. -/
theorem runOpsRespond (rules : OpRules (d := d) (W := W) (ε := ε) (w := w) fits)
    (sx : Respond d (Scripts A N W ε w)) (tx : Respond d (Traces A N w))
    (response : ∀ mod g ts rs phase, Sound fits (sx mod g ts rs phase) (tx mod g ts rs phase))
    (mod : Module d) (hU : mod.Unmarked) (fuel : Nat) :
    ∀ f env os, ExceptPath fits
      (Func.runOps (protocol := .ofResponses sx) mod fuel f env os)
      (Func.runOps (protocol := .ofResponses tx) mod fuel f env os) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f env os
    match fuel, os with
    | 0, _ => simp only [Func.runOps]; exact pureExcept _
    | _ + 1, [] => simp only [Func.runOps]; exact check _
    | n + 1, o :: os =>
      simp only [Func.runOps, CallInteraction.ofResponses,
        CallInteraction.interactCall_unmarked (m := Scripts A N W ε w) hU,
        CallInteraction.interactCall_unmarked (m := Traces A N w) hU]
      all_goals repeat' first
        | apply pureExcept
        | apply check
        | (apply Sound.callWith rules.hooks; intro _ _ _)
        | (apply Sound.tailBody rules.hooks; intro _ _ _)
        | apply bindExcept; rotate_left; intro _
        | apply liftExceptT
        | apply rules.denote
        | apply rules.exit
        | apply rules.pick
        | apply exchange _ _ (fun phase => response _ _ _ _ phase); intro _ _ _ _
        | exact ih _ (by omega) _ _ _
        | split

/-- The callback-aware top-level run uses ordinary stack frames and covers
both successful and failing outcomes from the entry of the actual function. -/
theorem runRespond (rules : OpRules (d := d) (W := W) (ε := ε) (w := w) fits)
    (sx : Respond d (Scripts A N W ε w)) (tx : Respond d (Traces A N w))
    (response : ∀ mod g ts rs phase, Sound fits (sx mod g ts rs phase) (tx mod g ts rs phase))
    (mod : Module d) (hU : mod.Unmarked) (f : Func d)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    ExceptPath fits
      (f.run (interaction := .ofResponses sx) mod args fuel)
      (f.run (interaction := .ofResponses tx) mod args fuel) := by
  simp only [Func.run]
  apply bindExcept (Sound.callWith rules.hooks fun g env body =>
    runOpsRespond rules sx tx response mod hU fuel g env body)
  rintro (⟨vs,k⟩ | _) <;> exact pureExcept _

end Koan.Script.Sound
