import VersoManual
import Koan.Core.PointerLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on pointer offset obligations, which
renders `Koan.Core.PointerLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Pointer offset obligations: readable blocks" =>

:::moduleDocs (fingerprint := "6626653312860394939")
:::

:::readable Koan.Core.ptraddValue_poison Koan.Core.ptraddValue_isRefinedBy (pin := Koan.Core.ptraddValue) (fingerprint := "6461181417734492423")
*Theorems: the rule of $`\mathsf{ptradd}` is strict, and keeps
refinement.* For every width $`W`, the
{ref "The-koan-specification--Execution--Pointer-offset-rules"}[rule] of
$`\mathsf{ptradd}_W` gives $`\mathsf{poison}` when either operand is
$`\mathsf{poison}`. So on operands that refine others, it gives a result
that refines the other's: a poison operand gives poison, which every
pointer refines, and a pointer or an integer is refined only by itself.
:::

:::readable Koan.Core.ptradd_propagatesPoison Koan.Core.ptradd_returnsOnDefined Koan.Core.ptradd_total Koan.Core.ptradd_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.ptraddValue) (fingerprint := "12307595196484370803")
*Theorem: the pointer offset is lawful.* For every memory $`N` and width
$`W`, under koan's execution rules, $`\mathsf{ptradd}_{N,W}` meets every
obligation of an op that
{ref "The-koan-specification--Execution--Poison-classes"}[propagates poison]:

* _Poison out_: on a poison operand, its one result is poison.
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on the pointer with no provenance at
  offset 0 and the integer 0, it gives a result.
* _Totality and monotonicity_: it gives exactly one result on every
  operand vector, and that result keeps refinement, since its rule is
  strict.

The theorems hold at every memory and every width, even ones that
validation rejects.
:::

:::readable Koan.Core.ptradd_neverUB Koan.Core.ptradd_makesNoPoison (pin := Koan.NeverUBSetM) (pin := Koan.MakesNoPoisonSetM) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.ptraddValue) (fingerprint := "4283799691090713801")
*Theorems: the pointer offset is pure.* $`\mathsf{ptradd}_{N,W}` is
never UB, and on a pointer and an integer, neither poison, it gives a
pointer, not poison. So it meets the
{ref "The-koan-specification--Execution--Effect-obligations"}[effect obligations]
of the empty set of effects that it declares.
:::
