import Koan.Gpu.ScriptedAsm
import KoanRef.ScriptMachine

/-!
# Installing assembly in the scripted machine

This augments the enclosing world's operation handler at assembly sites.
Calls, volatile operations, and assembly all resume with the same cursor.
The table for unobservable assembly belongs to the whole world supplied to
the machine, so entering a callee does not restart its answers.
-/

namespace KoanRef

open Koan

/-- Add assembly to the active handlers of a core/GPU world. -/
def withAssembly {N W A : Type} [DecidableEq N] {w : N → Nat}
    (other : Machine.OpHandler CoreGpu A N W w)
    (μ : Nat → N) (inject : Act Core.AsmRequest Core.AsmTraceAnswer → A)
    (read : List Core.Ty → W → Except String Core.AsmTraceAnswer) (oracle : Core.AsmOracle N) :
    Machine.OpHandler CoreGpu A N W w where
  select op := Gpu.opAssembly op || other.select op
  respond op selected args state :=
    if h : Gpu.opAssembly op = true then Gpu.consumeAssembly μ inject read oracle op h args state
    else other.respond op (by simpa [Bool.eq_false_iff.mpr h] using selected) args state

section
variable {N W A : Type} [DecidableEq N] {w : N → Nat}
  (other : Machine.OpHandler CoreGpu A N W w)
  (μ : Nat → N) (inject : Act Core.AsmRequest Core.AsmTraceAnswer → A)
  (read : List Core.Ty → W → Except String Core.AsmTraceAnswer) (oracle : Core.AsmOracle N)

/-- Installing assembly preserves the callback machine's decreasing script budget. -/
theorem withAssembly_remaining
    (remaining : ∀ op h args s, (other.respond op h args s).2.remaining.length ≤ s.remaining.length)
    (op h args s) :
    ((withAssembly other μ inject read oracle).respond op h args s).2.remaining.length ≤ s.remaining.length := by
  simp only [withAssembly]
  split
  · exact (Gpu.consumeAssembly_cursor μ inject read oracle _ _ _ _).remaining_le
  · apply remaining

/-- At each callback depth, installing ordinary assembly acts preserves the
existing operation handler's invariant on the reversed observed prefix. -/
theorem withAssembly_records (holds : List A → Prop)
    (ordinary : ∀ act log, holds log → holds (inject act :: log))
    (records : ∀ op h args s, holds s.revActs → holds (other.respond op h args s).2.revActs)
    (op h args s) (before : holds s.revActs) :
    holds ((withAssembly other μ inject read oracle).respond op h args s).2.revActs := by
  simp only [withAssembly]
  split
  · exact (Gpu.consumeAssembly_cursor μ inject read oracle _ _ _ _).preserves holds ordinary before
  · exact records _ _ _ _ before

end

end KoanRef
