import VersoManual
import Koan.Execution.TraceStepPaths
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a traced run of ops, one step at a time, which renders
`Koan.Execution.TraceStepPaths` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A traced run of ops, one step at a time: readable blocks" =>

:::moduleDocs (fingerprint := "14982157097463008562")
:::

:::readable Koan.Func.tStepPath_iff (pin := Koan.Func.TStepPath) (fingerprint := "16957170859054957812")
*Definition and theorem: the ways a step goes on.* A path of the traced run
of $`o :: os` with $`n + 1` steps, from $`s`, that is not stuck goes on in
one of the fifteen ways of a traced step, each from $`s`, and every such
way is a path of the run. Among them:

* a terminator's exit hits UB after the acts $`t`; or returns, after $`t`,
  in $`s'`, giving its operands back with $`n` steps left; or goes to a
  block, after $`t`, from $`s'`, whose run with $`n` steps ends the path
  after $`t`;
* an op with no callee hits UB after $`t`, or gives results after $`t`,
  in $`s'`, from which the rest of the block runs with $`n` steps, after
  $`t`;
* a call's callee, in its frame, hits UB, or runs out of fuel, or returns
  values after $`t` in $`s'` with $`k` steps left, and the rest of the
  block runs from $`s'` with $`\min(k, n)` steps, after $`t`;
* a call to a symbol that names no function of the module, which declares
  it for the call's types: the external-call rule hits UB after $`t`, or
  gives results of the call's result types after $`t`, in $`s'`, from
  which the rest of the block runs with $`n` steps, after $`t`;
* a proper tail call's callee, in its caller's place, ends the path after
  the acts of the call (ADR-2026-11-09-1553).
:::
