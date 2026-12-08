import Koan.Execution.CallbackPath
import Koan.Execution.CallbackDispatches

/-!
# Attaching a call's answer to its exchange path

A waiting declaration's exchange at budget `m` answers the world's callback
and runs the body at `enter m`, then continues at `min k (m - 1)`. The
answer is one `PathToPhase.resume` step from the waiting pair's phase and
state to the resumed `.returned` wait; a path that already reaches the
waiting pair extends with `PathToPhase.append`. At the selected budgets
(`CCfg.select_back`) the body's return is fixed, so the step's trace is
`t₀ ++ t`.
-/

namespace Koan.CallInteraction

variable {B σ : Type} {d : Dialect} [TyDenote d.Ty]

/-- The exchange's answer at budget `m`: the callback response, the body's
return at `enter m`, and the resumed `.returned` wait at `min k (m - 1)`. -/
theorem PathToPhase.return_step
    (respond : CallBoundary d → TraceM B σ (CallResponse d))
    (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM B σ))
    {phase : CallBoundary d} {s : σ} {g : Func d} {vs : List (DVal d)}
    {t₀ : List B} {s₁ : σ} {ret : List (DVal d)} {k : Nat} {t : List B}
    {s₂ : σ} {m : Nat}
    (hresp : respond phase s (.ok (.invoke g vs, t₀, s₁)))
    (hbody : (enter m g vs).run s₁ (.ok (.ok (.ret (ret, k)), t, s₂)))
    (hm : 0 < m) :
    PathToPhase respond enter m phase s (t₀ ++ (t ++ [])) (min k (m - 1)) (.returned ret) s₂ := by
  have hm' : m - 1 + 1 = m := by omega
  have hres := PathToPhase.resume (respond := respond) (enter := enter) (n := m - 1)
    hresp (hm'.symm ▸ hbody) (PathToPhase.refl (min k (m - 1)) (.returned ret) s₂)
  simpa only [hm'] using hres

/-- A path that reaches the waiting pair extends by the exchange's answer at
budget `m`, its stop budget. -/
theorem PathToPhase.extend
    (respond : CallBoundary d → TraceM B σ (CallResponse d))
    (enter : Nat → Func d → List (DVal d) → BodyResult d (TraceM B σ))
    {n : Nat} {start : CallBoundary d} {s : σ} {trace : List B}
    {m : Nat} {phase : CallBoundary d} {sm : σ}
    (path : PathToPhase respond enter n start s trace m phase sm)
    {g : Func d} {vs : List (DVal d)} {t₀ : List B} {s₁ : σ}
    {ret : List (DVal d)} {k : Nat} {t : List B} {s₂ : σ}
    (hresp : respond phase sm (.ok (.invoke g vs, t₀, s₁)))
    (hbody : (enter m g vs).run s₁ (.ok (.ok (.ret (ret, k)), t, s₂)))
    (hm : 0 < m) :
    PathToPhase respond enter n start s (trace ++ (t₀ ++ (t ++ []))) (min k (m - 1))
      (.returned ret) s₂ :=
  PathToPhase.append respond enter path (PathToPhase.return_step respond enter hresp hbody hm)

end Koan.CallInteraction
