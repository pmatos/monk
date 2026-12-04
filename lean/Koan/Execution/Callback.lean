import Koan.Execution.ExtCall

/-!
# Callback exchanges

A pending declaration can return immediately or give control to a module
function. A successful callback returns its typed values to the same
declaration, which can request another callback. The evaluator supplies
the module, a bounded function-entry continuation and the shared budget.
-/

namespace Koan

/-- A function body can be stuck, exhaust the shared budget, or return values and remaining fuel. -/
abbrev BodyResult (d : Dialect) [TyDenote d.Ty] (m : Type → Type) :=
  ExceptT Stuck m (Result (List (DVal d) × Nat))

/-- An atomic call takes the dialect's external rule. An interactive call can execute module code. -/
inductive CallInteraction (d : Dialect) [TyDenote d.Ty] (m : Type → Type) where
  | atomic (call : Name → List (DVal d) → List d.Ty → m (List (DVal d)))
  | interact (apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty →
      (fuel : Nat) → ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m) → BodyResult d m)

attribute [class] CallInteraction

/-- The existing external rule supplies the interaction in layers without callbacks. -/
abbrev defaultCallInteraction {d : Dialect} [TyDenote d.Ty] {m : Type → Type} [DialectExtCall d m] :
    CallInteraction d m := .atomic DialectExtCall.extCall
attribute [instance low] defaultCallInteraction

/-- The arguments on the first transfer to the world, or the results
the callback most recently returned to that same world invocation. -/
inductive CallBoundary (d : Dialect) [TyDenote d.Ty] where
  | invoke (args : List (DVal d))
  | returned (args : List (DVal d))

/-- The world can finish this invocation, or invoke a real function of
the module at its parameter types. -/
inductive CallResponse (d : Dialect) [TyDenote d.Ty] where
  | finish (vals : List (DVal d))
  | invoke (target : Func d) (args : List (DVal d))

variable {d : Dialect} [TyDenote d.Ty] {m : Type → Type} [Monad m]

/-- Every response belongs to a particular pending declaration, including
the response following a callback. The handler types and checks the values
and actions against the current memories and the matched declaration. -/
abbrev Respond (d : Dialect) [TyDenote d.Ty] (m : Type → Type) :=
  Module d → Name → List d.Ty → List d.Ty → CallBoundary d → m (CallResponse d)

/-- Keep running the same invocation after each successful callback.
A returned body has spent at least one step on its terminator. The
minimum records that decrease even for an arbitrary body oracle. -/
def CallInteraction.exchange (respond : CallBoundary d → m (CallResponse d)) (bound : Nat)
    (enter : (k : Nat) → k ≤ bound → Func d → List (DVal d) → BodyResult d m) :
    (fuel : Nat) → fuel ≤ bound → CallBoundary d → BodyResult d m
  | n, h, phase => do
    match ← ExceptT.lift (respond phase) with
    | .finish vs => pure (.ret (vs, n))
    | .invoke f vs =>
      match ← enter n h f vs with
      | .fuelExhausted => pure .fuelExhausted
      | .ret (ret, k) =>
        match hFuel : n with
        | 0 => pure .fuelExhausted
        | n + 1 => CallInteraction.exchange respond bound enter (min k n) (by omega) (.returned ret)
termination_by n _ _ => n
decreasing_by omega

namespace CallInteraction

/-- A callback body that runs on the stated fuel is independent of the
enclosing bound used to justify recursion. After a return a resumed
exchange can therefore take its current fuel as its bound. -/
theorem exchange_bound (respond : CallBoundary d → m (CallResponse d))
    (enter : Nat → Func d → List (DVal d) → BodyResult d m) (n : Nat) :
    ∀ (bound : Nat) (h : n ≤ bound) (phase : CallBoundary d),
    exchange respond bound (fun k _ => enter k) n h phase =
      exchange respond n (fun k _ => enter k) n (Nat.le_refl _) phase := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bound h phase
    conv => lhs; rw [exchange]
    conv => rhs; rw [exchange]
    congr 1; funext request
    cases request with
    | finish vs => rfl
    | invoke f vs =>
      dsimp only
      congr 1; funext result
      cases result with
      | fuelExhausted => rfl
      | ret pair =>
        obtain ⟨ret,k⟩ := pair
        cases n with
        | zero => rfl
        | succ prev =>
          dsimp only
          rw [ih (min k prev) (by omega) bound, ih (min k prev) (by omega) (prev + 1)]

end CallInteraction

/-- Declaration calls share the program's budget and invoke ordinary
Koan code in its own frame for every callback the world requests. -/
@[instance_reducible] def CallInteraction.ofResponses (respond : Respond d m) : CallInteraction d m :=
  .interact fun mod name params args results fuel enter =>
    exchange (respond mod name params results) fuel enter fuel (by omega) (.invoke args)

end Koan
