import Koan.Core.AsmWorld

/-!
# Assembly without a supplied world

A run ranges over possible ordered answers and one oracle for all of its
unobservable assembly. The set of memory outcomes forgets the trace only
after the whole computation, so a later lookup with the same key cannot
silently acquire another answer.
-/

namespace Koan.Core

open Memory

variable {N E A α : Type} {w : N → Nat}

abbrev AsmProgram (N : Type) (w : N → Nat) (E A α : Type) :=
  AsmOracle N → TraceM (Act E A) (TraceState N w) α

/-- Run with no supplied world. Each legal population of the keyed oracle
contributes its runs; each observable occurrence can receive its own permitted answer. -/
def asmNoWorld (p : AsmProgram N w E A α) : StateT (TraceState N w) SetM α :=
  fun s result => match result with
    | .ok (v, s') => ∃ oracle acts, p oracle s (.ok (v, acts, s'))
    | .ub reason => ∃ oracle acts, p oracle s (.error (reason, acts))

/-- The state-free projection also hides the internal memory and handles of
the run after their effects on its result have been accounted for. -/
def asmNoWorldValues (p : AsmProgram N w E A α) (s : TraceState N w) : SetM α :=
  fun result => match result with
    | .ok v => ∃ s', asmNoWorld p s (.ok (v, s'))
    | .ub r => asmNoWorld p s (.ub r)

/-- A fixed oracle supplies the same answer to the same block, operands
and read contents, including when those allocations were visited in a
different order. -/
theorem AsmOracle.keyed {k l : AsmKey N} (oracle : AsmOracle N) (h : k.Agrees l)
    {a b : AsmResponse AsmAnswer} (ha : oracle.answer k = some a) (hb : oracle.answer l = some b) :
    a = b := by
  rw [oracle.agrees h, hb] at ha
  exact Option.some.inj ha.symm

/-- Every path in any chosen world gives a possible result without a world. -/
theorem asmNoWorld_of_path {p : AsmProgram N w E A α} {s s' : TraceState N w}
    {oracle : AsmOracle N} {v : α} {tr}
    (h : p oracle s (.ok (v, tr, s'))) : asmNoWorld p s (.ok (v, s')) :=
  ⟨oracle, tr, h⟩

end Koan.Core
