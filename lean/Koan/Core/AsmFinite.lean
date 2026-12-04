import Koan.Core.AsmScript
import Koan.Execution.TraceFinite

/-! A selected ordered response and one fixed keyed oracle determine at
most one return from an assembly site. All possible worlds together can
still allocate blocks of arbitrarily many sizes. -/

namespace Koan.Core

variable {N : Type} [DecidableEq N] {w : N → Nat}

def AsmStep.atWorld (oracle : AsmOracle N) (ordered : Option AsmTraceAnswer) :
    AsmStep N w → Option (TraceEnd (Act AsmRequest AsmTraceAnswer) (TraceState N w) (List (DVal CoreDialect)))
  | .ordered event resume => do
    let a ← ordered
    return asmEnd [⟨event, a⟩] (← resume a)
  | .keyed key resume => do
    let a ← oracle.answer key
    return asmEnd [] (← resume a)

omit [DecidableEq N] in
theorem AsmStep.atWorld_returns (oracle : AsmOracle N) (ans : Nat → Option AsmTraceAnswer)
    (step : AsmStep N w) {vs tr st} (path : step.admits oracle (.ok (vs, tr, st)))
    (agrees : Act.Agrees ans tr) : step.atWorld oracle (ans 0) = some (.ok (vs, tr, st)) := by
  cases step with
  | ordered event resume =>
    obtain ⟨a, result, reply, end_⟩ := path
    cases result with
    | error r => cases end_
    | ok returned =>
      obtain ⟨values, after⟩ := returned
      cases end_
      have zero : ans 0 = some a := agrees 0 ⟨event, a⟩ rfl
      simp [atWorld, zero, reply, asmEnd]
  | keyed key resume =>
    obtain ⟨a, result, keyAnswer, reply, end_⟩ := path
    cases result with
    | error r => cases end_
    | ok returned =>
      obtain ⟨values, after⟩ := returned
      cases end_
      simp [atWorld, keyAnswer, reply, asmEnd]

/-- At each fixed world the existing traced finite-branching guarantee
continues to hold even for allocating instructions. -/
theorem traceAsm_finite (μ : Nat → N) (oracle : AsmOracle N) (b : AsmBlock)
    (rs : List Ty) (args : List (DVal CoreDialect)) :
    TraceFinitelyMany (traceAsm (w := w) μ oracle b rs args) := by
  intro s ans
  let step := asmStep μ b rs args s
  refine ⟨((step.atWorld oracle (ans 0)).bind Except.toOption).toList, fun vs tr st path agrees => ?_⟩
  have found := step.atWorld_returns oracle ans ((asmStep_admits μ oracle b rs args s _).mpr path) agrees
  simp [found, Except.toOption]

end Koan.Core
