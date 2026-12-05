import VersoManual
import Koan.Core.FloatBitcastLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on bit cast obligations, which renders
`Koan.Core.FloatBitcastLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Bit cast obligations: readable blocks" =>

:::moduleDocs (fingerprint := "14370939192145512878")
:::

:::readable Koan.Core.unaryStrict_bitcastValue (pin := Koan.Core.UnaryStrict) (pin := Koan.Core.bitcastValue) (fingerprint := "14057004999053050222")
*Theorem: a bit cast is strict.* For every width $`N`, the
{ref "The-koan-specification--Execution--Bit-cast-rules"}[rule] of
$`\mathsf{bitcast}` gives poison on poison, so it
{ref "The-koan-specification--Execution--Width-change-obligations"}[keeps refinement],
as the width changes do.
:::

:::readable Koan.Core.toBits_propagatesPoison Koan.Core.toBits_returnsOnDefined Koan.Core.toBits_total Koan.Core.toBits_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.bitcastValue) (fingerprint := "11211995152254858812")
*Theorem: a bit cast from a float to its bits is lawful.* For every
format $`\mathsf{float}\langle e,m \rangle`, under koan's execution rules,
the bit cast to $`\mathsf{i}N` with $`N = 1+e+m` meets every obligation of
an op that {ref "The-koan-specification--Execution--Poison-classes"}[propagates poison]:

* _Poison out_: on a poison operand, its one result is poison.
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on the float whose bits are all zero,
  $`+0`, it gives a result.
* _Totality and monotonicity_: it gives exactly one result on every
  operand, and that result keeps refinement, since its rule is strict.

The theorems hold at every format, even one that validation rejects: they
need nothing of $`e` and $`m`.
:::

:::readable Koan.Core.ofBits_propagatesPoison Koan.Core.ofBits_returnsOnDefined Koan.Core.ofBits_total Koan.Core.ofBits_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.bitcastValue) (fingerprint := "14356024419084787301")
*Theorem: a bit cast from bits to a float is lawful.* For every format
$`\mathsf{float}\langle e,m \rangle`, the bit cast from $`\mathsf{i}N` with
$`N = 1+e+m` to the float meets the same obligations, by the same
argument: poison out, never UB, a result on the zero vector, and exactly
one result on every operand, which keeps refinement.
:::
