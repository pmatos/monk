import VersoManual
import Koan.Core.FloatOfIntLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the obligations of the conversions
from integers to floats, which renders `Koan.Core.FloatOfIntLaws`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Conversion obligations: readable blocks" =>

:::moduleDocs (fingerprint := "15696027449897798448")
:::

:::readable Koan.Core.intToFloat_ends Koan.Core.intToFloat_map (pin := Koan.Core.intToFloat) (pin := Koan.Core.Ends) (pin := Koan.MonadMorphism.KeepsChoiceUB) (fingerprint := "8114293035221034392")
*Theorems: the rules of the conversions end, and mean the same in
another monad.* On every operand, the rule of $`\mathsf{sitofp}` and of
$`\mathsf{uitofp}`
{ref "The-koan-specification--Execution--Float-arithmetic-obligations"}[ends]:
on a value it is a float result, and on poison it is
$`\mathsf{pure}~\mathsf{poison}`. A monad morphism that
{ref "The-koan-specification--Execution--Monad-morphisms"}[keeps choice and UB]
maps each rule in one monad to the same rule in the other. So in
`koan-ref`'s
{ref "The-koan-specification--Execution--Choice-trees"}[tree of choices]
each rule has as its set what it is in the set monad, and `koan-ref run`'s
modes give the spec's outcomes on the conversions.
:::

:::readable Koan.Core.intToFloatOp (pin := Koan.Core.Op) (fingerprint := "12885866383922249204")
*Definition: the conversion of a signedness.* $`\mathrm{conv}^r_{N,e,m}(\mathit{true})`
is $`\mathsf{sitofp}_{N,e,m}~r`, and $`\mathrm{conv}^r_{N,e,m}(\mathit{false})`
is $`\mathsf{uitofp}_{N,e,m}~r`, so that the theorems below are stated once
for both, and for every rounding mode $`r`.
:::

:::readable Koan.Core.intToFloat_propagatesPoison Koan.Core.intToFloat_returnsOnDefined Koan.Core.intToFloat_total Koan.Core.intToFloat_monotone Koan.Core.intToFloat_neverUB Koan.Core.intToFloat_makesNoPoison (pin := Koan.PropagatesPoison) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.NeverUBSetM) (pin := Koan.MakesNoPoisonSetM) (pin := Koan.Core.Op.denote?) (fingerprint := "14414856490277618555")
*Theorem: $`\mathsf{sitofp}` and $`\mathsf{uitofp}` are lawful, from every
width to every format.* Under koan's execution rules, each meets every
obligation of an op that
{ref "The-koan-specification--Execution--Poison-classes"}[propagates poison],
and the obligations of a pure op, by the reasons the
{ref "The-koan-specification--Execution--Float-arithmetic-obligations"}[float arithmetic of one operand]
does, on an integer operand:

* _Poison out_: on a poison operand, its one result is poison.
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on the integer $`0` it gives a result.
* _Totality_: it has a way to end on every operand.
* _Monotonicity_: a poison operand gives poison, which every result
  refines, and a defined operand is refined only by itself.
* _No UB and no poison_: it is never UB, and on a defined operand every
  result is defined.

The theorems hold at every width, format and rounding mode, even ones
that validation rejects: they need nothing of $`r`, $`N`, $`e` and $`m`.
:::
