import VersoManual
import Koan.Execution.MemoryFiniteCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a callee's budget with ops of
finitely many outcomes, which renders `Koan.Execution.MemoryFiniteCall`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "A callee's budget, with ops of finitely many outcomes: readable blocks" =>

:::moduleDocs (fingerprint := "7703663076023538302")
:::

:::readable Koan.Func.memCall_notExhausted_of_ops (pin := Koan.HooksFinite) (fingerprint := "16426131758027868421")
*Theorem: the same callee has a budget.* Let the dialect's places be
monotone with memory and have
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many outcomes].
Let the source's call of $`g` on $`w^*` from the memories $`S` never hit
UB and not run out of fuel at the budget $`N`, and let the target's call
of $`g` be on arguments $`w'^*` that refine $`w^*`, from memories $`S'`
that refine $`S`. Suppose that the ops of $`g`, from any environments and
memories that refine others, have a budget in the target at which they do
not run out of fuel, whenever the source's ops from the others never hit
UB and do not run out of fuel at $`N`. Then the target's call has such a
budget.

The target's call makes finitely many lists of slots from $`S'`, and its
callee receives finitely many lists of arguments, with finitely many
memories; each is allowed by the source's, which does not hit UB. So the
largest of finitely many budgets, one for each, serves them all.
:::

:::readable Koan.MemBlackBox.notExhausted Koan.Func.memCall_notExhausted_of_finite (pin := Koan.MemBlackBox) (fingerprint := "10717841307614981772")
*Theorems: a callee of the target has a budget.* Let the source's callee,
called on $`w^*` from the memories $`S`, never hit UB and not run out of
fuel at the budget $`N`, and let the target's call be on arguments that
refine $`w^*`, from memories that refine $`S`.

* A
  {ref "The-koan-specification--Memory--Calls-as-black-boxes___-with-memory"}[black box]
  of the target has a budget at which it does not run out of fuel: if it
  ran out of fuel at every budget, it would diverge, and its source would
  then diverge or hit UB.
* So does every callee of the target, when the run of the same function
  at $`N` has such a budget: a callee is the same function in both
  modules, or a black box.
:::
