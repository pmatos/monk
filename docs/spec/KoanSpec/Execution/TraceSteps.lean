import VersoManual
import Koan.Execution.TraceSteps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the first steps of a marked trace, which renders
`Koan.Execution.TraceSteps` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The first steps of a marked trace: readable blocks" =>

:::moduleDocs (fingerprint := "11362641484247527233")
:::

:::readable Koan.Step.ticks Koan.Step.ticks_append (fingerprint := "15264323961558093936")
*Definition: steps.* $`\mathrm{ticks}(m)` is the number of steps
$`\mathsf{tick}` of the marked trace $`m`.

*Theorem.* $`\mathrm{ticks}(m \mathbin{+\!\!+} m') = \mathrm{ticks}(m) + \mathrm{ticks}(m')`.
:::

:::readable Koan.Step.upTo_prefix Koan.Step.upTo_mono Koan.Step.upTo_upTo Koan.Step.upTo_of_prefix Koan.Step.upTo_of_ticks_le Koan.Step.upTo_append_of_lt Koan.Step.actsOf_prefix (fingerprint := "1834684140991760500")
*Theorems: first steps.* Write $`m{\restriction}N` for the first $`N`
steps of $`m`, everything before its step $`N + 1`, and $`m \preceq m'`
for "$`m` starts $`m'`".

* $`m{\restriction}N \preceq m`, and $`m{\restriction}N \preceq m{\restriction}N'`
  when $`N \le N'`;
* $`(m{\restriction}N'){\restriction}N = m{\restriction}N` when $`N \le N'`;
* $`m \preceq m'` implies $`m{\restriction}N \preceq m'{\restriction}N`;
* $`m{\restriction}N = m` when $`\mathrm{ticks}(m) \le N`;
* $`(m \mathbin{+\!\!+} r){\restriction}N = m{\restriction}N` when $`N < \mathrm{ticks}(m)`;
* $`m \preceq m'` implies that the acts of $`m` start the acts of $`m'`.
:::

:::readable Koan.Step.upTo_isRefinedBy (fingerprint := "4224682262735622786")
*Theorem.* Marked traces $`m \sqsubseteq m'`, a step by a step and an act
by an act that refines it, have $`m{\restriction}N \sqsubseteq m'{\restriction}N`.
:::

:::readable Koan.List.IsPrefix.getElem?_some Koan.List.IsRefinedPrefix.of_prefix (fingerprint := "12313455056686710821")
*Theorems: lists.* A list that starts $`l'` has, at each of its places, the element of $`l'` there. A
list refined by a prefix of $`l'` is refined by a prefix of each list that
$`l'` starts.
:::

:::readable Koan.List.exists_often (fingerprint := "12245040938439311886")
*Theorem: the pigeonhole principle.* When, at infinitely many budgets $`n`
with $`P(n)`, the value $`g(n)` lies in the finite list $`L`, some member
$`a` of $`L` is $`g(n)` at infinitely many budgets $`n` with $`P(n)`.
:::
