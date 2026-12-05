import VersoManual
import Koan.Core.FloatToIntLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the obligations of the conversions
from floats to integers, which renders `Koan.Core.FloatToIntLaws`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Integer conversion obligations: readable blocks" =>

:::moduleDocs (fingerprint := "3868084710913541396")
:::

:::readable Koan.Core.floatToIntOp (pin := Koan.Core.Op) (fingerprint := "16046576766378475967")
*Definition: the conversion of a signedness.* $`\mathrm{conv}_{e,m,N}(\mathit{true})`
is $`\mathsf{fptosi}_{e,m,N}`, and $`\mathrm{conv}_{e,m,N}(\mathit{false})`
is $`\mathsf{fptoui}_{e,m,N}`, so that the theorems below are stated once
for both.
:::

:::readable Koan.Core.unaryStrict_floatToInt (pin := Koan.Core.UnaryStrict) (pin := Koan.Core.floatToInt) (fingerprint := "725963623407274138")
*Theorem: the rule is strict.* For every format, width and signedness,
the rule of the conversion gives $`\mathsf{poison}` on
$`\mathsf{poison}`, as the
{ref "The-koan-specification--Execution--Width-change-obligations"}[width changes]
do.
:::

:::readable Koan.Core.floatToInt_propagatesPoison Koan.Core.floatToInt_returnsOnDefined Koan.Core.floatToInt_total Koan.Core.floatToInt_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (fingerprint := "11031710858877273038")
*Theorem: $`\mathsf{fptosi}` and $`\mathsf{fptoui}` are lawful, from every
format to every width.* Under koan's execution rules, each meets every
obligation of an op that
{ref "The-koan-specification--Execution--Poison-classes"}[propagates poison]:

* _Poison out_: on a poison operand, its one result is poison.
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on the bits $`0`, which are $`+0`, it
  gives a result.
* _Totality_: it gives exactly one result on every operand.
* _Monotonicity_: its rule is strict, so a poison operand gives poison,
  which every result refines, and a defined operand is refined only by
  itself.

Unlike the conversions from integers, neither meets the obligation of no
poison: an integer out of range, an infinity or a NaN gives poison on a
defined operand, so each declares $`\mathsf{mayPoison}`. The theorems hold
at every format and width, even ones that validation rejects: they need
nothing of $`e`, $`m` and $`N`.
:::
