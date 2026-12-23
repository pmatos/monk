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

:::moduleDocs (fingerprint := "7614935957210747287")
:::

:::readable Koan.Func.memTail_notExhausted_of_ops (pin := Koan.HooksStateMonotone) (pin := Koan.HooksFinite) (fingerprint := "12819777057598939027")
*Theorem: a tail call of the same function with a budget.* A tail call of
a function that both modules name, in the target on arguments that refine
the source's, from memories that refine the source's, has a budget at
which it does not run out of fuel, when the source's tail call never hits
UB and does not run out of fuel at $`N`, the places are monotone with
memory and have finitely many outcomes, and the callee's ops have such a
budget from any environments and memories that refine others. From the
memories with the caller's frame left and a fresh one entered, the callee
receives finitely many arguments, each refined by the source's or UB in
the source, and the largest of their budgets serves (#53's stage 3b).
:::

:::readable Koan.Func.memTail_notExhausted_of_finite (pin := Koan.MemCallsRefined) (pin := Koan.SomeUB) (fingerprint := "2393458164761945523")
*Theorem: a tail call's callee of the target with a budget.* A tail call's
callee in the target, on arguments that refine the source's, from memories
that refine the source's, has a budget at which it does not run out of
fuel, when the source's callee never hits UB and does not run out of fuel
at $`N`, and the run of the same function at $`N` has such a budget: the
same function by that hypothesis, and a
{ref "The-koan-specification--Memory--Calls-as-black-boxes___-with-memory"}[black box]
because its target cannot diverge where its source does not. A tail call
runs the places of its arguments in both modules, so it asks that the
places be monotone with memory and have finitely many outcomes. A black box
speaks of whole calls, so the places of both modules' functions also do the default, unless the two
modules name the same function at every symbol (the human's ruling on
#260; #293 tracks a black box's tail run).
:::

:::readable Koan.Func.TailRunsOut Koan.Func.TailRunsOut.down (pin := Koan.Func.memTail) (fingerprint := "15606183733931643992")
*Definition and theorem: a tail call that runs out of fuel.* A path of a
tail call of $`f`, with $`n` steps for its callee, to the symbol $`s` on
the arguments $`\vec{a}`, from the memories $`S_1`, runs out of fuel in the
callee. With fewer steps for its callee it runs out of fuel too.
:::

:::readable Koan.Func.memOps_notExhausted_tail (pin := Koan.OpsFinite) (pin := Koan.SomeUB) (fingerprint := "5165700511266886466")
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
