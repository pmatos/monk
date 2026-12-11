import VersoManual
import Koan.Execution.RefineBudget
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on budgets of a run that the source allows, which renders
`Koan.Execution.RefineBudget` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Budgets of a run that the source allows: readable blocks" =>

:::moduleDocs (fingerprint := "146345982816372301")
:::

:::readable Koan.AllowedBelow (pin := Koan.SomeUB) (fingerprint := "484835013689542770")
*Definition: a source that allows a path at a budget, with a ratio of
steps.* Let $`B` be a number, $`S` a source, a run of ops at every budget
$`N`, written $`S_N`, and $`N` one budget. $`S` _allows at_ $`N`, _with
the ratio_ $`B`, an end $`e'` of the target as follows:

* $`\mathsf{fuel\_exhausted}` when $`\mathsf{fuel\_exhausted} \in S_N`, or
  $`S` hits UB at some budget;
* $`\mathsf{ret}~(u'^*, k')` when $`\mathsf{fuel\_exhausted} \in S_N`, or
  $`S` hits UB at some budget, or $`\mathsf{ret}~(u^*, k) \in S_N` for
  values with $`u^* \sqsubseteq u'^*` and steps with
  $`B \cdot (k + 1) \leq k'`;
* UB, and a stuck end, always: they ask nothing here.

A target that diverges runs out of fuel at every budget, and the source
must then diverge too, or hit UB at some budget. A path that runs out of
fuel holds no value to follow, so this relates budgets instead: the
target, with many more steps, either keeps the source running at $`N`, or
returns while leaving at least $`B` times the steps that the source
leaves, plus $`B`.
:::

:::readable Koan.AllowedBelow.of_someUB Koan.AllowedBelow.of_exhausted Koan.AllowedBelow.of_step Koan.AllowedBelow.of_not Koan.AllowedBelow.callOps (pin := Koan.AllowedBelow) (pin := Koan.SomeUB) (fingerprint := "8544269846665628308")
*Theorems: four ways to show that a source allows a path at a budget.* Let
$`S` and $`C` be sources and $`B`, $`N` and $`N'` numbers.

* If $`S` hits UB at some budget, $`S` allows every end at every budget.
* If $`\mathsf{fuel\_exhausted} \in S_N`, $`S` allows every end at $`N`.
* If every end of $`C_N` that is not stuck is an end of $`S_{N'}`, and
  $`S` hits UB at some budget whenever $`C` does, then every end that
  $`C` allows at $`N`, $`S` allows at $`N'`, with the same ratio.
* $`S` allows every end that is UB or stuck, at every budget.

The third is how the proof below steps back from what the source does
after one op to the whole.

And, as for a source that allows a path, a call of $`g` on arguments that
refine others allows below what the call on those others does, once $`g` is
entered, when the dialect's places are monotone and its body, on an
environment that refines another, is allowed below by its body on the
other: the places take no fuel, and each keeps the refinement or lets the
source hit UB first.
:::

:::readable Koan.BlackBox.allowedBelow (pin := Koan.AllowedBelow) (pin := Koan.BlackBox) (fingerprint := "8522630998913612022")
*Theorem: a black box's source allows its target's path at a budget.* Let
$`(g, g')` be a
{ref "The-koan-specification--Execution--Calls-as-black-boxes"}[black box]
from $`M` to $`M'` with the bound $`\beta`, and let the vectors of values
$`a` and $`a'`, of the same types, satisfy $`a_i \sqsubseteq a'_i` for
each $`i`. Let $`N_0` and $`n` be budgets with

$$`\beta + (\beta + 1) \cdot (N_0 + 1) \leq n`

Let entering $`g'` with $`a'` start at $`p'^*` in $`G'`, and let $`e'`,
neither stuck nor UB, be an end of $`\mathrm{run}_{M'}(n, g', G', p'^*)`.
Then entering $`g` with $`a` starts, at some $`p^*` in some $`G`, and the
source $`m \mapsto \mathrm{run}_M(m, g, G, p^*)` allows $`e'` at $`N_0`
with the ratio $`\beta + 1`.

Here the budgets part. If $`g'` diverges on $`a'`, the black box's
refinement gives that $`g` diverges on $`a`, so runs out of fuel at
$`N_0`, or hits UB at some budget. Otherwise $`g'` runs out of fuel at no
budget from $`\beta` on, so a run of it that returns uses at most
$`\beta` steps, and leaves at least $`n - \beta` of them. Then $`g` runs
out of fuel at $`N_0`, or, by
{ref "The-koan-specification--Execution--Fuel-and-progress"}[fuel monotonicity],
returns at $`N_0` what the black box allows, leaving at most $`N_0`
steps, which keeps the ratio.
:::

:::readable Koan.CallsRefined.callee_allowedBelow Koan.CallsRefined.tailCallee_allowedBelow Koan.AllowedBelow.tailOps (pin := Koan.CallsRefined) (pin := Koan.AllowedBelow) (fingerprint := "11092326943752962411")
*Theorem: the source's callee allows what the target's callee does, at a
budget.* Let the target module $`M'` run each call as the source $`M`
does, with the bound $`\beta`, each symbol naming the same function in
both or a {ref "The-koan-specification--Execution--Calls-as-black-boxes"}[black box], with $`M` declaring each symbol that $`M'` declares and $`M'` able to call each symbol that $`M` can, and let every function of $`M` have
{ref "The-koan-specification--Execution--Returns-and-UB___-followed-back"}[monotone ops].
Let the symbol $`s` name the function $`g_0` in $`M'`, let
$`a \sqsubseteq a'`, position by position, be vectors of values of the
same types, and let entering $`g_0` with $`a'` start at $`p'^*` in $`G'`.
Let $`\beta + (\beta + 1) \cdot (N_0 + 1) \leq n`. Suppose that the
induction gives this, for these ops: if $`g_0` and $`p'^*` have monotone
ops, then for all {ref "The-koan-specification--Execution--Refined-environments"}[environments]
$`E \sqsubseteq E'`, every end of
$`\mathrm{run}_{M'}(n, g_0, E', p'^*)` is allowed at $`N_0` with the
ratio $`\beta + 1` by $`m \mapsto \mathrm{run}_M(m, g_0, E, p'^*)`. Then
for every end $`e'` of $`\mathrm{run}_{M'}(n, g_0, G', p'^*)` that is
neither stuck nor UB, $`s` names a function $`g` in $`M`, entering $`g`
with $`a` starts at some $`p^*` in some $`G`, and
$`m \mapsto \mathrm{run}_M(m, g, G, p^*)` allows $`e'` at $`N_0` with the
ratio $`\beta + 1`.

The same function is covered by the induction, and a black box by the
previous theorem.

The same holds of a tail call's callee. A tail call runs only the places
of its arguments, while a black box speaks of whole calls: so the places do
the default here, unless no symbol names a black box (the human's ruling on
#260; #293 tracks a black box's tail run).
A tail call's hop in the target is allowed below by the source's when the
places are monotone and the callee's body is.
:::
