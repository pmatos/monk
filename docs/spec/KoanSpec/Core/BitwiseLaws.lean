import VersoManual
import Koan.Core.BitwiseLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on bitwise and shift obligations, which
renders `Koan.Core.BitwiseLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Bitwise and shift obligations: readable blocks" =>

:::moduleDocs (fingerprint := "8530803813266176142")
:::

:::readable Koan.Core.strict_andValues Koan.Core.strict_orValues Koan.Core.strict_xorValues (pin := Koan.Core.Strict) (pin := Koan.Core.andValues) (pin := Koan.Core.orValues) (pin := Koan.Core.xorValues) (fingerprint := "9052911537951556670")
*Theorem: the rules of $`\mathsf{and}`, $`\mathsf{or}` and $`\mathsf{xor}`
are strict.* At every width, each of the three
{ref "The-koan-specification--Execution--Bitwise-and-shift-rules"}[rules]
combines two values bit by bit, and gives poison when either operand is
poison, so it is
{ref "The-koan-specification--Execution--Arithmetic-obligations"}[strict]:
a poison operand gives poison.
:::

:::readable Koan.Core.strict_shiftValues Koan.Core.strict_shlValues Koan.Core.strict_lshrValues Koan.Core.strict_ashrValues (pin := Koan.Core.Strict) (pin := Koan.Core.shiftValues) (pin := Koan.Core.shlValues) (pin := Koan.Core.lshrValues) (pin := Koan.Core.ashrValues) (fingerprint := "14624756929531388019")
*Theorem: a shift is strict, whatever it shifts by.* For every way $`s` to
shift a vector of $`N` bits by an amount, the
{ref "The-koan-specification--Execution--Bitwise-and-shift-rules"}[shift rule]
built on $`s` is strict. That rule gives $`s(a, n)` on a value $`a` and an
amount $`n`, read as unsigned, when $`n < N`; poison when $`n \ge N`; and
poison when either operand is poison. So the rules of $`\mathsf{shl}`,
$`\mathsf{lshr}` and $`\mathsf{ashr}`, which shift left, right filling
with zeros, and right filling with the sign bit, are strict.

A shift by $`N` or more gives poison on two values as well. That does not
stop the rule being strict, which speaks only of poison operands, and a
defined amount is refined only by itself, so it changes no proof below.
:::

:::readable Koan.Core.and_propagatesPoison Koan.Core.and_returnsOnDefined Koan.Core.and_total Koan.Core.and_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.andValues) (fingerprint := "17979463686825903955")
*Theorem: $`\mathsf{and}` is lawful.* For every width $`w`, under koan's
execution rules, $`\mathsf{and}_w` meets every obligation of an op that
{ref "The-koan-specification--Execution--Poison-classes"}[propagates poison]:

* _Poison out_: on two operands of which one is poison, every result it
  gives is poison, since its rule is
  {ref "The-koan-specification--Execution--Arithmetic-obligations"}[strict].
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on $`0` and $`0` it gives a result.
* _Totality and monotonicity_: it gives exactly one result on every two
  operands, and that result keeps refinement, since its rule is strict.
:::

:::readable Koan.Core.or_propagatesPoison Koan.Core.or_returnsOnDefined Koan.Core.or_total Koan.Core.or_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.orValues) (fingerprint := "6499252164827625873")
*Theorem: $`\mathsf{or}` is lawful.* For every width $`w`, under koan's
execution rules, $`\mathsf{or}_w` propagates poison, returns a result on
defined operands, and is total and monotone, for the reasons that
$`\mathsf{and}` is: its rule is strict, never UB, gives a result on $`0`
and $`0`, and gives exactly one result on every two operands.
:::

:::readable Koan.Core.xor_propagatesPoison Koan.Core.xor_returnsOnDefined Koan.Core.xor_total Koan.Core.xor_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.xorValues) (fingerprint := "12691087415369839585")
*Theorem: $`\mathsf{xor}` is lawful.* For every width $`w`, under koan's
execution rules, $`\mathsf{xor}_w` propagates poison, returns a result on
defined operands, and is total and monotone, for the reasons that
$`\mathsf{and}` is.
:::

:::readable Koan.Core.shl_propagatesPoison Koan.Core.shl_returnsOnDefined Koan.Core.shl_total Koan.Core.shl_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.shlValues) (fingerprint := "12097340848080929349")
*Theorem: $`\mathsf{shl}` is lawful.* For every width $`w`, under koan's
execution rules, $`\mathsf{shl}_w` propagates poison, returns a result on
defined operands, and is total and monotone. A poison value or a poison
amount gives only poison, and a shift is never UB. On the value $`0` and
the amount $`0` it gives a result: at a width above zero, the value
itself, and at width zero, where every amount is too large, poison, which
is a result too. It gives exactly one result on every two operands, and
its rule is strict, so it is monotone.
:::

:::readable Koan.Core.lshr_propagatesPoison Koan.Core.lshr_returnsOnDefined Koan.Core.lshr_total Koan.Core.lshr_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.lshrValues) (fingerprint := "14655829172945874700")
*Theorem: $`\mathsf{lshr}` is lawful.* For every width $`w`, under koan's
execution rules, $`\mathsf{lshr}_w` propagates poison, returns a result
on defined operands, and is total and monotone, for the reasons that
$`\mathsf{shl}` is.
:::

:::readable Koan.Core.ashr_propagatesPoison Koan.Core.ashr_returnsOnDefined Koan.Core.ashr_total Koan.Core.ashr_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.ashrValues) (fingerprint := "17437541156771981637")
*Theorem: $`\mathsf{ashr}` is lawful.* For every width $`w`, under koan's
execution rules, $`\mathsf{ashr}_w` propagates poison, returns a result
on defined operands, and is total and monotone, for the reasons that
$`\mathsf{shl}` is.
:::
