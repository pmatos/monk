import Koan.Core.AsmAccess

/-! Matching accesses suffice to replay each fixed world's genuine answer.
Projecting across all possible worlds takes the witness already chosen for
the target run, so repeated keys remain consistent throughout. -/

namespace Koan.Core

open Memory

variable {N E A α : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N)
  {s t : TraceState N w}

/-- Fixed-world inclusion retains the exact observed responses, return
value or program fault, and relates the final memory and persistent escapes. -/
def AsmPathRefined (p : TraceM A (TraceState N w) α) (s : TraceState N w) :
    TraceEnd A (TraceState N w) α → Prop
  | .ok (v, tr, after) => ∃ before, p s (.ok (v, tr, before)) ∧ before ⊑ after
  | .error (r, tr) => p s (.error (r, tr))

theorem traceAsm_matched (oracle : AsmOracle N) (b : AsmBlock) (rs : List Ty)
    (args : List (DVal CoreDialect)) (agree : AsmAccessAgrees μ b rs args s t)
    {out} (path : traceAsm μ oracle b rs args t out) :
    AsmPathRefined (traceAsm μ oracle b rs args) s out := by
  let src := asmView μ b.decl.effects.reads s args
  let dst := asmView μ b.decl.effects.reads t args
  unfold traceAsm at path
  by_cases observable : b.decl.effects.observable = true
  · rw [ite_eq_left observable] at path
    rcases path with ⟨answer, vs, target, result, rfl⟩ | ⟨why, may, rfl⟩
    · obtain ⟨source, srcResult, related⟩ := answerAsm_refined μ b rs args agree.state agree.views result
      refine ⟨source, ?_, related⟩
      simp only [traceAsm, observable, ↓reduceIte]
      exact .inl ⟨answer, vs, source, srcResult, by rw [agree.request observable]⟩
    · change traceAsm μ oracle b rs args s (.error _)
      simp only [traceAsm, observable, ↓reduceIte]
      exact .inr ⟨why, may, by rw [agree.request observable]⟩
  · rw [ite_eq_right observable] at path
    have same := oracle.agrees (agree.key (Bool.eq_false_iff.mpr observable))
    change (match oracle.answer (asmKey μ b rs args dst) with
      | none => False
      | some (.ub r) => _
      | some (.returned a) => _) at path
    cases lookup : oracle.answer (asmKey μ b rs args dst) with
    | none => rw [lookup] at path; exact path.elim
    | some ans =>
      rw [lookup] at path
      have sourceLookup : oracle.answer (asmKey μ b rs args src) = some ans := same.trans lookup
      dsimp only [src] at sourceLookup
      cases ans with
      | ub why =>
        obtain ⟨may, rfl⟩ := path
        change traceAsm μ oracle b rs args s (.error _)
        simp only [traceAsm, ite_eq_right observable, sourceLookup, may, and_self]
      | returned answer =>
        obtain ⟨vs, target, result, rfl⟩ := path
        obtain ⟨source, srcResult, related⟩ := answerPureAsm_refined μ b rs args agree.state agree.views result
        refine ⟨source, ?_, related⟩
        simp only [traceAsm, ite_eq_right observable, sourceLookup]
        exact ⟨vs, source, srcResult, rfl⟩

/-- All-world projection of a fixed-world matching proof. The supplying
oracle is chosen once for the complete target run and is retained for its
matching source. No bound on the set of possible responses is required. -/
theorem asmNoWorld_matched {p q : AsmProgram N w E A α}
    (atWorld : ∀ oracle out, q oracle t out → AsmPathRefined (p oracle) s out)
    {out} (path : asmNoWorld q t out) :
    match out with
    | .ub r => asmNoWorld p s (.ub r)
    | .ok (a, after) => ∃ before, asmNoWorld p s (.ok (a, before)) ∧ before ⊑ after := by
  cases out with
  | ub r =>
    obtain ⟨oracle, tr, witness⟩ := path
    exact ⟨oracle, tr, atWorld oracle _ witness⟩
  | ok pair =>
    obtain ⟨a, after⟩ := pair
    obtain ⟨oracle, tr, witness⟩ := path
    obtain ⟨before, source, related⟩ := atWorld oracle _ witness
    exact ⟨before, ⟨oracle, tr, source⟩, related⟩

end Koan.Core
