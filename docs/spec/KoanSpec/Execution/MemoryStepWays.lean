import VersoManual
import Koan.Execution.MemoryStepWays
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the ways a step with memory goes on, which renders
`Koan.Execution.MemoryStepWays` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The ways a step with memory goes on: readable blocks" =>

:::moduleDocs (fingerprint := "16345901607236357252")
:::

:::readable Koan.Func.MemCallsAt Koan.Func.MemTailsAt (pin := Koan.Module.callable) (pin := Koan.Module.tailCallable) (fingerprint := "6393253898102618432")
*Definition: the callee of a call, and of a tail call, with memory.* The
op $`o`, on the operands $`\vec{v}`, from the memories $`S`, with $`n`
steps left after its own, calls the symbol $`s` on the arguments
$`\vec{a}` with $`n'` steps for the callee, from the memories $`S_1`: the
symbol it names, on $`\vec{v}`, with $`n' = n`, from $`S_1 = S`; or, when
its callee is picked, the symbol its rule
$`\mathrm{pick}_o(\mathrm{callable}_M(\ldots), \vec{v})(S)` picks, on
$`\vec{v}` but its first value, with $`n = n' + 1`, from the memories
$`S_1` the rule ends with (#48). A tail call of the function $`f` is the
same, but a picked callee is one of the functions that $`M` can tail-call
from $`f`, $`\mathrm{tailCallable}_M(\ldots, \mathrm{res}(f), \mathrm{resAttrs}(f))`
(ADR-2026-11-09-1553).
:::

:::readable Koan.Func.MemStepPath (pin := Koan.Func.runOps) (pin := Koan.Func.memCall) (pin := Koan.Func.memTail) (fingerprint := "10825797715323551747")
*Definition: the ways a step with memory goes on.* A path of
$`\mathrm{ops}_M(n + 1, f, E, o~o^*) \mathbin{@} S` goes on by its first
op $`o` in one of these ways. In each, $`o` owns no region of the core's
kind and its operands $`\vec{v}` are found in $`E`. Then:

* $`o` is a terminator with no callee, the last op of its block, and
  $`\mathrm{exit}_o(\vec{v})(S)` hits UB, which the path hits; or returns
  with the memories $`S'`, and the path returns $`((\vec{v}, S'), n)` when
  $`o`'s operands are of $`f`'s result types; or goes to the successor
  $`i` with the memories $`S'`, and the path goes on by the jump's block,
  from $`S'`, with $`n` steps;
* $`o` is a terminator with a callee, the last op of its block, a proper
  tail call (ADR-2026-11-09-1553): it tail-calls a symbol on arguments
  $`\vec{a}` with $`n'` steps, from the memories $`S_1`; the symbol names
  the function $`g` of $`M`, of $`f`'s result types, which the tail call
  enters on $`\vec{a}` at the ops $`b^*`, and the path is a path of
  $`\mathrm{tail}_M(n', g, \vec{a}, b^*) \mathbin{@} S_1`: in $`f`'s
  place, its callee receives $`\vec{a}` through their places and its ops
  run on them. Or its callee is picked and its rule hits UB, which the
  path hits, or picks a symbol with no step left, $`n = 0`, and the path
  runs out of fuel;
* $`o` calls no function, and $`\mathrm{denote}_o(\vec{v})(S)` hits UB,
  which the path hits, or gives results $`\vec{r}` with the memories
  $`S'`, which bind, and the path goes on from $`S'` with $`n` steps;
* $`o` calls a symbol on arguments $`\vec{a}` with $`n'` steps, from the
  memories $`S_1`. Then the symbol names the function $`g` of $`M`, which
  the call enters on $`\vec{a}` at the ops $`b^*`, and
  $`\mathrm{call}_M(n', g, \vec{a}, b^*) \mathbin{@} S_1` hits UB or runs out
  of fuel, which the path does; or returns $`((\vec{w}, T), k)`, of the
  call's result types, which bind, and the path goes on from $`T` with
  $`\min(k, n')` steps; or the symbol names no function of $`M`, $`M`
  declares it for the types of $`\vec{a}` and the results of $`o`, and the
  external-call rule, UB with memory, ends the path in UB;
* $`o`'s callee is picked and its rule hits UB, which the path hits, or
  picks a symbol with no step left, $`n = 0`, and the path runs out of
  fuel.

This mirrors
{ref "The-koan-specification--Execution--A-run-of-ops___-one-step-at-a-time"}[the ways a step goes on]
in the set monad, each step from the memories that the step before it
ended with.
:::
