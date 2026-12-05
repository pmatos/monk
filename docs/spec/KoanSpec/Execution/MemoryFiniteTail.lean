import VersoManual
import Koan.Execution.MemoryFiniteTail
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a tail call's callee that does not run out of fuel, which renders
`Koan.Execution.MemoryFiniteTail` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A tail call's callee that does not run out of fuel: readable blocks" =>

:::moduleDocs (fingerprint := "7993509719613183734")
:::

:::readable Koan.Func.memCall_notExhausted_of_finite (pin := Koan.MemCallsRefined) (pin := Koan.SomeUB) (fingerprint := "10279404486802063997")
*Theorem: a callee of the target with a budget.* A callee of the target,
called on arguments that refine the source's call's, from memories that
refine the source's call's, has a budget at which it does not run out of
fuel, when the source's callee never hits UB and does not run out of fuel
at $`N`, and the run of the same function at $`N` has such a budget: the
same function by that hypothesis, and a black box because its target
cannot diverge where its source does not.
:::

:::readable Koan.Func.memTail_exhausted_iff Koan.Func.memTail_ub_of_call (pin := Koan.Func.memTail) (pin := Koan.Func.memCall) (fingerprint := "8144853359535135420")
*Theorems: a tail call's callee as a callee.* A proper tail call's callee
runs out of fuel exactly when it does as a callee called from the memories
with the caller's frame left, and its UB there is UB of the tail call's
callee (ADR-2026-11-09-1553).
:::

:::readable Koan.Func.TailRunsOut Koan.Func.TailRunsOut.down (pin := Koan.Func.memTail) (fingerprint := "10494465829420739619")
*Definition and theorem: a tail call that runs out of fuel.* A path of a
tail call of $`f`, with $`n` steps for its callee, to the symbol $`s` on
the arguments $`\vec{a}`, from the memories $`S_1`, runs out of fuel in the
callee. With fewer steps for its callee it runs out of fuel too.
:::

:::readable Koan.Func.memOps_notExhausted_tail (pin := Koan.OpsFinite) (pin := Koan.SomeUB) (fingerprint := "14637012036657817407")
*Theorem: a tail call bounds its target.* Let the ops $`o~o^*` start with
a proper tail call, the source's run of them with memory never hit UB and
not run out of fuel at $`N + 1`, and its rule that picks a callee have
finitely many outcomes. From an environment and memories that refine the
source's, the target's run of the same ops has a budget at which it does
not run out of fuel, when the run at each budget up to $`N` of each
function has such a budget. The tail call picks among finitely many
symbols, from finitely many memories, and each callee, run as a callee
from the memories with the caller's frame left, has a budget of its own;
the largest, plus one, serves.
:::
