import VersoManual
import Koan.Core.FloatConvertLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the obligations of the conversions
between float formats, which renders `Koan.Core.FloatConvertLaws`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Format conversion obligations: readable blocks" =>

:::moduleDocs (fingerprint := "14918496803399433974")
:::

:::readable Koan.Core.convertFloat_ends Koan.Core.convertFloat_map (pin := Koan.Core.convertFloat) (pin := Koan.Core.Ends) (pin := Koan.MonadMorphism.KeepsChoiceUB) (fingerprint := "15449978408091985649")
*Theorems: the rules of the conversions between formats end, and mean the same in
another monad.* On every operand, the rule of $`\mathsf{fpext}` and
of $`\mathsf{fptrunc}`
{ref "The-koan-specification--Execution--Float-arithmetic-obligations"}[ends]:
on a value it is a float result, and on poison it is
$`\mathsf{pure}~\mathsf{poison}`. A monad morphism that
{ref "The-koan-specification--Execution--Monad-morphisms"}[keeps choice and UB]
maps each rule in one monad to the same rule in the other. So in
`koan-ref`'s
{ref "The-koan-specification--Execution--Choice-trees"}[tree of choices]
each rule has as its set what it is in the set monad, and `koan-ref run`'s
modes give the spec's outcomes on the conversions between formats.
:::

:::readable Koan.Core.convertOp (pin := Koan.Core.Op) (fingerprint := "12436954686510562557")
*Definition: the conversion of a kind.* $`\mathrm{conv}_{e,m,e',m'}(\mathit{none})`
is $`\mathsf{fpext}_{e,m,e',m'}`, which has no rounding mode, and
$`\mathrm{conv}_{e,m,e',m'}(r)` is $`\mathsf{fptrunc}_{e,m,e',m'}~r`, with
the mode $`r`, so that the theorems below are stated once for both.
:::

:::readable Koan.Core.convertFloat_propagatesPoison Koan.Core.convertFloat_returnsOnDefined Koan.Core.convertFloat_total Koan.Core.convertFloat_monotone Koan.Core.convertFloat_neverUB Koan.Core.convertFloat_makesNoPoison (pin := Koan.PropagatesPoison) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.NeverUBSetM) (pin := Koan.MakesNoPoisonSetM) (pin := Koan.Core.Op.denote?) (fingerprint := "16653993462493106643")
*Theorem: $`\mathsf{fpext}` and $`\mathsf{fptrunc}` are lawful, between
every two formats.* Under koan's execution rules, each meets every
obligation of an op that
{ref "The-koan-specification--Execution--Poison-classes"}[propagates poison],
and the obligations of a pure op, by the reasons the
{ref "The-koan-specification--Execution--Float-arithmetic-obligations"}[float arithmetic of one operand]
does, with its result in another format:

* _Poison out_: on a poison operand, its one result is poison.
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on the bits $`0`, which are $`+0`, it
  gives a result.
* _Totality_: it has a way to end on every operand.
* _Monotonicity_: a poison operand gives poison, which every result
  refines, and a defined operand is refined only by itself.
* _No UB and no poison_: it is never UB, and on a defined operand every
  result is defined, a NaN's included.

The theorems hold at every two formats and every rounding mode, even a
pair or a mode that validation rejects for the op: they need nothing of
$`e`, $`m`, $`e'`, $`m'` and the mode.
:::
