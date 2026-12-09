import Koan.Execution.ScriptTree

/-!
# Widening how a script answers an act

A scripted computation follows its traced semantics with respect to a
relation that says which raw answer fits which act. A wider relation, one
that accepts every pair the first accepts, keeps every such fact: the
answers that a trace consumes, the records of a path, and the simulation
itself. One world's reader can so be combined with another's, as a world
that answers both calls and assembly does.
-/

namespace Koan.Script

variable {A σ W ε α : Type} {fits wider : W → A → Prop}

/-- The answers a trace consumes under one relation, it consumes under a wider one. -/
theorem Consumes.mono (widen : ∀ word act, fits word act → wider word act) :
    ∀ {before trace after}, Consumes fits before trace after → Consumes wider before trace after
  | _, _, _, .nil rest => .nil rest
  | _, _, _, .cons head tail => .cons (widen _ _ head) (Consumes.mono widen tail)

/-- The records of a path under one relation hold under a wider one. -/
theorem Records.mono (widen : ∀ word act, fits word act → wider word act) {s out : State A σ W} {tr : List A}
    (h : Records fits s tr out) : Records wider s tr out :=
  ⟨h.revActs, h.consumed.mono widen⟩

/-- A computation that follows its traced semantics under one relation
follows it under a wider one. -/
theorem Sound.mono (widen : ∀ word act, fits word act → wider word act) {x : M A σ W ε α} {y : TraceM A σ α}
    (h : Sound fits x y) : Sound wider x y := by
  intro s result out path
  have sim := h s result out path
  cases result with
  | ok a =>
    obtain ⟨tr, rec, run⟩ := sim
    exact ⟨tr, rec.mono widen, run⟩
  | error err =>
    cases err with
    | misfit _ => trivial
    | ub r =>
      obtain ⟨tr, rec, run⟩ := sim
      exact ⟨tr, rec.mono widen, run⟩

end Koan.Script
