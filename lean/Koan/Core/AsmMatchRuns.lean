import Koan.Core.AsmAnswerRenaming

/-! # Matching inline assembly in fixed and possible worlds

Read and write capabilities, typed operands and a consistent keyed oracle
suffice to replay an assembly step. Public acts and program UB stay identical;
program results, fresh memory and escapes use the same allocation renaming.
Projecting away the world quantifies over complete oracles, so visits to one
key in different call frames keep their correlation.
-/

namespace Koan.Core

open Memory

variable {N A E : Type} [DecidableEq N] {w : N → Nat} (μ : Nat → N) {R : Renaming N}
    {s t : TraceState N w}

/-- A successful path preserves returned program values up to the renaming.
A program fault has precisely its observed prefix and reason. -/
def AsmPathUnder (R : Renaming N) (p : TraceM A (TraceState N w) (List (DVal CoreDialect)))
    (s : TraceState N w) : TraceEnd A (TraceState N w) (List (DVal CoreDialect)) → Prop
  | .ok (vs, tr, after) => ∃ values before, p s (.ok (values, tr, before)) ∧
      values.mapM (asmRenameValue μ R) = some vs ∧ AsmStateUnder μ R before after
  | .error (r, tr) => p s (.error (r, tr))

theorem traceAsm_under (srcOracle dstOracle : AsmOracle N) (b : AsmBlock) (rs : List Ty)
    (xs ys : List (DVal CoreDialect)) (agree : AsmAccessUnder μ R b rs xs ys s t)
    (initial : AsmStateUnder μ R s t)
    (cap : AsmCapabilitiesUnder μ R b.decl.effects (asmView μ b.decl.effects.reads s xs)
      (asmView μ b.decl.effects.reads t ys))
    (oracles : srcOracle.Matches μ R dstOracle) {out}
    (path : traceAsm μ dstOracle b rs ys t out) :
    AsmPathUnder μ R (traceAsm μ srcOracle b rs xs) s out := by
  let src := asmView μ b.decl.effects.reads s xs
  let dst := asmView μ b.decl.effects.reads t ys
  unfold traceAsm at path
  by_cases observable : b.decl.effects.observable = true
  · rw [ite_eq_left observable] at path
    rcases path with ⟨answer, vs, target, result, rfl⟩ | ⟨why, may, rfl⟩
    · obtain ⟨values, before, replay, renamed, related⟩ :=
        answerAsm_under μ agree.operands initial cap result
      refine ⟨values, before, ?_, renamed, related⟩
      simp only [traceAsm, observable, ↓reduceIte]
      exact .inl ⟨answer, values, before, replay, by rw [agree.ordered observable]⟩
    · change traceAsm μ srcOracle b rs xs s (.error _)
      simp only [traceAsm, observable, ↓reduceIte]
      exact .inr ⟨why, may, by rw [agree.ordered observable]⟩
  · rw [ite_eq_right observable] at path
    change (match dstOracle.answer (asmKey μ b rs ys dst) with
      | none => False
      | some (.ub r) => _
      | some (.returned a) => _) at path
    cases lookup : dstOracle.answer (asmKey μ b rs ys dst) with
    | none => rw [lookup] at path; exact path.elim
    | some ans =>
      rw [lookup] at path
      obtain ⟨sourceAns, sourceLookup, mapped⟩ :=
        oracles.answer μ R (agree.keyed (Bool.eq_false_iff.mpr observable)) lookup
      cases sourceAns with
      | ub why =>
        cases mapped
        obtain ⟨may, rfl⟩ := path
        change traceAsm μ srcOracle b rs xs s (.error _)
        simp only [traceAsm, ite_eq_right observable, sourceLookup, may, and_self]
      | returned a =>
        change Option.map AsmResponse.returned (a.rename μ R) = some ans at mapped
        obtain ⟨answer, matched, rfl⟩ := Option.map_eq_some_iff.mp mapped
        obtain ⟨vs, target, result, rfl⟩ := path
        obtain ⟨values, before, replay, renamed, related⟩ :=
          answerPureAsm_under μ agree.injective agree.operands initial cap matched result
        refine ⟨values, before, ?_, renamed, related⟩
        simp only [traceAsm, ite_eq_right observable, sourceLookup]
        exact ⟨values, before, replay, rfl⟩

/-- Each target world is paired once for a whole program. Its fixed typing,
memory capabilities and keyed answers then give the possible-world inclusion
even when the set of memories or permitted answers is infinite. -/
theorem asmNoWorld_under {p q : AsmProgram N w E A (List (DVal CoreDialect))}
    (paired : ∀ target : AsmOracle N, ∃ source : AsmOracle N,
      ∀ out, q target t out → AsmPathUnder μ R (p source) s out)
    {out} (path : asmNoWorld q t out) :
    match out with
    | .ub r => asmNoWorld p s (.ub r)
    | .ok (vs, after) => ∃ values before, asmNoWorld p s (.ok (values,before)) ∧
        values.mapM (asmRenameValue μ R) = some vs ∧ AsmStateUnder μ R before after := by
  cases out with
  | ub r =>
    obtain ⟨target, tr, witness⟩ := path
    obtain ⟨source, run⟩ := paired target
    exact ⟨source, tr, run _ witness⟩
  | ok pair =>
    obtain ⟨vs, after⟩ := pair
    obtain ⟨target, tr, witness⟩ := path
    obtain ⟨source, run⟩ := paired target
    obtain ⟨values, before, replay, mapped, related⟩ := run _ witness
    exact ⟨values, before, ⟨source, tr, replay⟩, mapped, related⟩

/-- Per-site access agreement and a pairing of consistent complete oracles
imply all-world inclusion for the instruction itself, including UB. The
pairing must give every target oracle a matching source oracle, which fails
for a renaming that is not onto the allocations a target answer can name
(#157). -/
theorem asmNoWorld_access_under (b : AsmBlock) (rs : List Ty) (xs ys : List (DVal CoreDialect))
    (access : AsmAccessUnder μ R b rs xs ys s t) (initial : AsmStateUnder μ R s t)
    (cap : AsmCapabilitiesUnder μ R b.decl.effects (asmView μ b.decl.effects.reads s xs)
      (asmView μ b.decl.effects.reads t ys))
    (worlds : ∀ target : AsmOracle N, ∃ source : AsmOracle N, source.Matches μ R target)
    {out} (possible : asmNoWorld (fun world => traceAsm μ world b rs ys) t out) :
    match out with
    | .ub r => asmNoWorld (fun world => traceAsm μ world b rs xs) s (.ub r)
    | .ok (vs, after) => ∃ values before,
        asmNoWorld (fun world => traceAsm μ world b rs xs) s (.ok (values,before)) ∧
        values.mapM (asmRenameValue μ R) = some vs ∧ AsmStateUnder μ R before after :=
  by
    have result := asmNoWorld_under μ (R := R) (s := s) (t := t)
      (p := fun world => traceAsm μ world b rs xs) (q := fun world => traceAsm μ world b rs ys)
      (fun dst => by
        obtain ⟨src, matched⟩ := worlds dst
        exact ⟨src, fun _ path => traceAsm_under μ src dst b rs xs ys access initial cap matched path⟩) possible
    cases out with
    | ub _ => exact result
    | ok pair => cases pair; exact result

end Koan.Core
