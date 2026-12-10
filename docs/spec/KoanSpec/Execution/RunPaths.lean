import VersoManual
import Koan.Execution.RunPaths
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the ways a step goes on, which
renders `Koan.Execution.RunPaths` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The ways a step goes on: readable blocks" =>

:::moduleDocs (fingerprint := "5093544140895733033")
:::

:::readable Koan.Func.stepPath_iff (pin := Koan.Func.runOps) (pin := Koan.Func.StepPath) (pin := Koan.Ev.NotStuck) (fingerprint := "15214912628396196054")
*Theorem: a step goes on in one of the fourteen ways.* Write
$`\mathrm{run}_M(n, f, E, o^*)` for the
{ref "The-koan-specification--Execution--The-interpreter"}[run of the ops]
$`o^*` of the function $`f` of the module $`M`, in the environment $`E`,
with $`n` steps of fuel, and take the
{ref "The-koan-specification--Execution--A-run-of-ops___-one-step-at-a-time"}[fourteen ways]
a step goes on. For every end $`e` that is not stuck,

$$`\begin{aligned} & e \in \mathrm{run}_M(n + 1, f, E, o\,o'^*) \\ \iff\ & \text{one of the fourteen ways} \\ & \text{ends with } e \end{aligned}`

The refinement proofs of the next sections compare two runs path by path,
one step at a time. This says once every case of a step, so that they need
not unfold the interpreter.
:::

:::readable Koan.Func.run_runOps_zero Koan.Func.run_runOps_nil (pin := Koan.Func.runOps) (pin := Koan.Ev.NotStuck) (fingerprint := "11553643438030194215")
*Theorems: a run with no fuel, and a block with no op left.* For every
module $`M`, function $`f`, environment $`E`, ops $`o^*` and budget $`n`:

* $`e \in \mathrm{run}_M(0, f, E, o^*) \iff e = \mathsf{fuel\_exhausted}`:
  a run with no fuel runs out of fuel, and does nothing else;
* no end that is not stuck is an end of
  $`\mathrm{run}_M(n + 1, f, E, \epsilon)`: a block with no op left, and
  so no terminator, is stuck.

With the fourteen ways of a step, these cover every run of ops.
:::
