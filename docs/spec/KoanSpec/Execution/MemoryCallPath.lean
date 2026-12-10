import VersoManual
import Koan.Execution.MemoryCallPath
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a call with memory, one place at a
time, which renders `Koan.Execution.MemoryCallPath` (ADR-2026-11-05-2012).
Each block explains declarations of that module and pins their
fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "A call with memory, one place at a time: readable blocks" =>

:::moduleDocs (fingerprint := "9812580566280810868")
:::

:::readable Koan.runFrom_bind_leave (pin := Koan.runFrom) (fingerprint := "9607414524486698142")
*Theorem: a run of ops, then the results a call gives.* Let a computation
$`x` of the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] be
followed by what a call does with its end: a run out of fuel stays out of
fuel, and a return of $`v^*` with $`k` steps left gives $`c(v^*)` and
returns it with the $`k` steps. From the memories $`S`, the whole ends with
$`e` exactly when $`x` ends with $`e` that is not a return, or $`x` returns
$`v^*` with $`k` steps and the memories $`S_3`, and $`c(v^*)` from $`S_3`
hits UB, which is $`e`, or gives $`w^*` with the memories $`S_4`, and $`e`
returns $`w^*` with $`S_4` and the $`k` steps.
:::

:::readable Koan.Func.MemCallPath Koan.Func.memCall_iff Koan.Func.memTail_iff Koan.Func.memTail_eq_default (pin := Koan.Func.memCall) (fingerprint := "16734232688606892471")
*Definition and theorem: the ways a call with memory ends.* Let a call of
$`g` on $`w^*` be entered at the ops $`o^*` of its entry block, from the
memories $`S`. It ends with $`e` exactly when $`e` is one of these:

* UB where the results get their slots, from $`S`;
* the slots $`\mathit{sl}^*` are made with the memories $`S_1`, and UB
  where the callee receives its arguments, from $`\mathrm{enter}(S_1)`;
* the slots are made, the callee receives $`u^*` with the memories
  $`S_2`, and $`o^*` runs on $`u^*` from $`S_2` to an end $`e` that is not
  a return: UB, a stuck run or a run out of fuel;
* as before, but $`o^*` returns $`v^*` with $`k` steps and the memories
  $`S_3`, and UB where the call gives its results for $`v^*`, given
  $`\mathit{sl}^*`, from $`S_3`;
* as before, but the call gives the results $`w^*` with the memories
  $`S_4`, and returns $`w^*` with $`\mathrm{exit}(S_4)` and the $`k` steps.

A run theorem about calls with memory reasons through these ways, so that
the places of a signature are steps of the call like any other.
A tail call hits UB in its argument places, from the memories with its
caller's frame left and a fresh one entered, or its callee's ops run on
the arguments those places give, from the memories they leave; with the
defaults, its ops run on the arguments as they are.
:::
