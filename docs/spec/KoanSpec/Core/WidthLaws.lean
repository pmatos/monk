import VersoManual
import Koan.Core.WidthLaws
import Koan.Core.Validation
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on width change obligations, which
renders `Koan.Core.WidthLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Width change obligations: readable blocks" =>

:::moduleDocs (fingerprint := "12865253532545409082")
:::

:::readable Koan.Core.UnaryStrict Koan.Core.UnaryStrict.isRefinedBy (pin := Koan.PoisonOr.IsRefinedBy) (fingerprint := "7498892387110562535")
*Definition: a strict rule on one value.* A rule $`g` that maps a value of
$`\mathsf{i}M` to a value of $`\mathsf{i}N` is _strict_ when
$`g(\mathsf{poison}) = \mathsf{poison}`.

*Theorem: a strict rule on one value keeps refinement.* For every strict
$`g` and all $`a, a' \in \llbracket \mathsf{i}M \rrbracket`, if
$`a \sqsubseteq a'`, then $`g(a) \sqsubseteq g(a')`.

If $`a` is poison, $`g(a)` is poison, which every value refines;
otherwise $`a'` is $`a`, and gives the same. It is the one-operand
counterpart of the
{ref "The-koan-specification--Execution--Arithmetic-obligations"}[strict rules]
of binary ops, and gives the monotonicity of the width changes below.
:::

:::readable Koan.Core.unaryStrict_zextValue Koan.Core.unaryStrict_sextValue Koan.Core.unaryStrict_truncValue (pin := Koan.Core.zextValue) (pin := Koan.Core.sextValue) (pin := Koan.Core.truncValue) (fingerprint := "12418236750434163094")
*Theorem: the width changes are strict.* For all widths $`M` and $`N`,
the {ref "The-koan-specification--Execution--Width-change-rules"}[rules] of
$`\mathsf{zext}`, $`\mathsf{sext}` and $`\mathsf{trunc}` from
$`\mathsf{i}M` to $`\mathsf{i}N` give poison on poison. On a value, at
the widths validation accepts, they put zeros above its bits, put copies of its top bit above them, or keep
its low $`N` bits.
:::

:::readable Koan.Core.zext_propagatesPoison Koan.Core.zext_returnsOnDefined Koan.Core.zext_total Koan.Core.zext_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.zextValue) (pin := Koan.Core.Op.Valid) (fingerprint := "18436950483676511692")
*Theorem: $`\mathsf{zext}` is lawful.* For all widths $`m` and $`n`,
under koan's execution rules, $`\mathsf{zext}_{m \to n}`, from $`\mathsf{i}m`
to $`\mathsf{i}n`, meets every obligation of an op that
{ref "The-koan-specification--Execution--Poison-classes"}[propagates poison]:

* _Poison out_: on a poison operand, its one result is poison.
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on $`0` it gives a result.
* _Totality and monotonicity_: it gives exactly one result on every
  operand, and that result keeps refinement, since its rule is strict.

The theorems hold at every pair of widths, even where $`n \le m`, which
validation rejects for $`\mathsf{zext}`: they need nothing of the widths.
:::

:::readable Koan.Core.sext_propagatesPoison Koan.Core.sext_returnsOnDefined Koan.Core.sext_total Koan.Core.sext_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.sextValue) (fingerprint := "13724052014081419615")
*Theorem: $`\mathsf{sext}` is lawful.* For all widths $`m` and $`n`,
under koan's execution rules, $`\mathsf{sext}_{m \to n}`, from $`\mathsf{i}m`
to $`\mathsf{i}n`, propagates poison, returns a result on defined operands,
and is total and monotone, for the reasons that $`\mathsf{zext}` is.
:::

:::readable Koan.Core.trunc_propagatesPoison Koan.Core.trunc_returnsOnDefined Koan.Core.trunc_total Koan.Core.trunc_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.truncValue) (fingerprint := "17144517751715826971")
*Theorem: $`\mathsf{trunc}` is lawful.* For all widths $`m` and $`n`,
under koan's execution rules, $`\mathsf{trunc}_{m \to n}`, from $`\mathsf{i}m`
to $`\mathsf{i}n`, propagates poison, returns a result on defined operands,
and is total and monotone, for the reasons that $`\mathsf{zext}` is.
:::
