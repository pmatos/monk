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

:::moduleDocs (fingerprint := "8341457924150449713")
:::

:::readable Koan.Func.memTail_exhausted_iff (pin := Koan.Func.memTail) (fingerprint := "3413187963720458149")
*Theorem: a tail call's callee runs out of fuel as its ops do.* A proper
tail call's callee runs out of fuel exactly when its ops do, from the
memories with the caller's frame left and a fresh one entered
(ADR-2026-11-09-1553).
:::

:::readable Koan.Func.memTail_notExhausted_of_finite (pin := Koan.MemCallsRefined) (pin := Koan.SomeUB) (fingerprint := "9335273380520142905")
*Theorem: a tail call's callee of the target with a budget.* A tail call's
callee in the target, on arguments that refine the source's, from memories
that refine the source's, has a budget at which it does not run out of
fuel, when the source's callee never hits UB and does not run out of fuel
at $`N`, and the run of the same function at $`N` has such a budget: the
same function by that hypothesis, and a
{ref "The-koan-specification--Memory--Calls-as-black-boxes___-with-memory"}[black box]
because its target cannot diverge where its source does not. A tail call
does not run the dialect's places of a signature yet, so a tail call of a
black box asks that the places do the default; a tail call of the same
function in both modules does not.
:::

:::readable Koan.Func.TailRunsOut Koan.Func.TailRunsOut.down (pin := Koan.Func.memTail) (fingerprint := "10494465829420739619")
*Definition and theorem: a tail call that runs out of fuel.* A path of a
tail call of $`f`, with $`n` steps for its callee, to the symbol $`s` on
the arguments $`\vec{a}`, from the memories $`S_1`, runs out of fuel in the
callee. With fewer steps for its callee it runs out of fuel too.
:::

:::readable Koan.Func.memOps_notExhausted_tail (pin := Koan.OpsFinite) (pin := Koan.SomeUB) (fingerprint := "8712871874242533162")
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
