import VersoManual
import Koan.Core.CompareLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on comparison and selection
obligations, which renders `Koan.Core.CompareLaws` (ADR-2026-11-05-2012).
Each block explains declarations of that module and pins their
fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Comparison and selection obligations: readable blocks" =>

:::moduleDocs (fingerprint := "1028285081875263726")
:::

:::readable Koan.Core.icmpValues_poison Koan.Core.icmpValues_isRefinedBy (pin := Koan.Core.icmpValues) (pin := Koan.PoisonOr.IsRefinedBy) (fingerprint := "11053412356725109999")
*Theorem: a poison operand of a comparison gives poison.* For every
{ref "The-koan-specification--Abstract-syntax--Core-ops"}[predicate]
$`p`, width $`w` and $`a, b \in \llbracket \mathsf{i}w \rrbracket`, if
$`a` or $`b` is poison, the
{ref "The-koan-specification--Execution--Comparison-and-selection-rules"}[comparison]
$`\mathrm{icmp}_p(a, b)` is the poison of $`\mathsf{i1}`. On two values it
is $`1` when $`p` holds of them and $`0` when it does not.

*Theorem: comparing refined operands refines the comparison.* For all
$`a, b, a', b' \in \llbracket \mathsf{i}w \rrbracket`, if
$`a \sqsubseteq a'` and $`b \sqsubseteq b'`, then
$`\mathrm{icmp}_p(a, b) \sqsubseteq \mathrm{icmp}_p(a', b')`.

These are the facts that the proofs that $`\mathsf{icmp}` is lawful need
of its rule. Its result is an $`\mathsf{i1}`, not an $`\mathsf{i}w`, so
the {ref "The-koan-specification--Execution--Arithmetic-obligations"}[strict rules]
of binary ops, which keep the width, do not apply as they are stated.
:::

:::readable Koan.Core.icmp_propagatesPoison Koan.Core.icmp_returnsOnDefined Koan.Core.icmp_total Koan.Core.icmp_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.icmpValues) (fingerprint := "18202216878040511043")
*Theorem: $`\mathsf{icmp}` is lawful, with every predicate.* For every
predicate $`p` and width $`w`, under koan's execution rules,
$`\mathsf{icmp}_w~p` meets every obligation of an op that
{ref "The-koan-specification--Execution--Poison-classes"}[propagates poison]:

* _Poison out_: on two operands of which one is poison, its result is the
  poison of $`\mathsf{i1}`.
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on $`0` and $`0` it gives a result.
* _Totality and monotonicity_: it gives exactly one result on every two
  operands, and that result keeps refinement, by the theorems above.
:::

:::readable Koan.Core.selectValues_isRefinedBy (pin := Koan.Core.selectValues) (pin := Koan.PoisonOr.IsRefinedBy) (fingerprint := "5482313404116607456")
*Theorem: selecting with refined operands refines the selection.* For
every width $`w`, all $`c, c' \in \llbracket \mathsf{i1} \rrbracket` and
all $`a, b, a', b' \in \llbracket \mathsf{i}w \rrbracket`, if
$`c \sqsubseteq c'`, $`a \sqsubseteq a'` and $`b \sqsubseteq b'`, then

$$`\mathrm{select}(c, a, b) \sqsubseteq \mathrm{select}(c', a', b')`

Here $`\mathrm{select}(c, a, b)` is the
{ref "The-koan-specification--Execution--Comparison-and-selection-rules"}[rule]
of $`\mathsf{select}`: $`a` when $`c` is $`1`, $`b` when $`c` is $`0`,
each as it is, poison or not, and poison when $`c` is poison. A poison
condition gives poison, which every value refines. A defined condition is
refined only by itself, so both sides choose the same operand, and the
chosen operand on the right refines the one on the left. The operand not
chosen plays no part, so it may be poison.
:::

:::readable Koan.Core.select_total Koan.Core.select_monotone (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.selectValues) (fingerprint := "10979158276370688972")
*Theorem: $`\mathsf{select}` is total and monotone.* For every width
$`w`, under koan's execution rules, $`\mathsf{select}_w` is
{ref "The-koan-specification--Execution--Poison-classes"}[total] and
{ref "The-koan-specification--Execution--Poison-classes"}[monotone]. It
gives exactly one result on every three operands, and that result keeps
refinement, by the theorem above. $`\mathsf{select}` is an exception to
poison propagation, since a poison operand that it does not choose gives
no poison, so these are the only obligations it has.
:::
