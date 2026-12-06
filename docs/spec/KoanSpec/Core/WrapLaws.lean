import VersoManual
import Koan.Core.WrapLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on arithmetic obligations, which renders
`Koan.Core.WrapLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Arithmetic obligations: readable blocks" =>

:::moduleDocs (fingerprint := "2447341226689798008")
:::

:::readable Koan.Core.Strict Koan.Core.Strict.isRefinedBy (pin := Koan.PoisonOr.IsRefinedBy) (fingerprint := "10956569412317806465")
*Definition: a strict rule.* A rule $`g` that maps two values of
$`\mathsf{i}N` to one is _strict_ when a poison operand gives poison:

$$`\begin{aligned} \forall a\, b.\ & a = \mathsf{poison} \,\lor\, b = \mathsf{poison} \\ & \implies g(a, b) = \mathsf{poison} \end{aligned}`

*Theorem: a strict rule keeps refinement.* For every strict $`g` and all
$`a, b, a', b' \in \llbracket \mathsf{i}N \rrbracket`, if
$`a \sqsubseteq a'` and $`b \sqsubseteq b'`, then
$`g(a, b) \sqsubseteq g(a', b')`.

Here $`\sqsubseteq` is the
{ref "The-koan-specification--Execution--Core-values"}[refinement of core values].
If an operand on the left is poison, $`g(a, b)` is poison, which every
value refines. If neither is, each operand on the right is the same value,
and so is the result. Most binary core ops have a strict rule, so this one
theorem gives most of their
{ref "The-koan-specification--Execution--Poison-classes"}[monotonicity]
proofs, here and in the next sections.
:::

:::readable Koan.Core.strict_addValues Koan.Core.strict_subValues Koan.Core.strict_mulValues (pin := Koan.Core.addValues) (pin := Koan.Core.subValues) (pin := Koan.Core.mulValues) (fingerprint := "17293292595361391586")
*Theorem: the sum, the difference and the product are strict.* At every
width, the rules of $`\mathsf{add}`, $`\mathsf{sub}` and
$`\mathsf{mul}` without flags are strict: each gives the result modulo
$`2^N` of two values, and poison when either operand is poison
({ref "The-koan-specification--Execution--Arithmetic-rules"}[arithmetic rules],
{ref "The-koan-specification--Execution--Wrap-flag-rules"}[wrap flag rules]).
:::

:::readable Koan.Core.Strict.wrapValues Koan.Core.strict_addWith Koan.Core.strict_subWith Koan.Core.strict_mulWith (pin := Koan.Core.wrapValues) (pin := Koan.Core.addWith) (pin := Koan.Core.subWith) (pin := Koan.Core.mulWith) (fingerprint := "5459291862956820472")
*Theorem: the flags keep a rule strict.* Let $`g` be a strict rule,
$`f` any
{ref "The-koan-specification--Abstract-syntax--Core-ops"}[wrap flags], and
$`u` and $`s` any two tests on two vectors of $`N` bits. The rule
that gives poison on two values when $`f` sets $`\mathsf{nuw}` and
$`u` holds of them, or sets $`\mathsf{nsw}` and $`s` holds, and
otherwise gives what $`g` gives, is strict.

A flag is checked only on two values, so on a poison operand the rule
gives what $`g` gives, which is poison. In koan's
{ref "The-koan-specification--Execution--Wrap-flag-rules"}[wrap flag rules],
$`u` and $`s` say that the exact result does not fit in $`N` bits,
read as unsigned and as signed. So $`\mathsf{add}`, $`\mathsf{sub}`
and $`\mathsf{mul}` with any flags have strict rules.
:::

:::readable Koan.Core.add_propagatesPoison Koan.Core.add_returnsOnDefined Koan.Core.add_total Koan.Core.add_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.addWith) (fingerprint := "11689073624311749422")
*Theorem: $`\mathsf{add}` is lawful, with any flags.* For every width
$`w` and flags $`f`, under koan's execution rules,
$`\mathsf{add}_w~f` meets every obligation of an op that
{ref "The-koan-specification--Execution--Poison-classes"}[propagates poison]:

* _Poison out_: on two operands of which one is poison, every result it
  gives is poison, since its rule is strict.
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on $`0` and $`0` it gives a result.
* _Totality and monotonicity_: it gives exactly one result on every two
  operands, and that result keeps refinement, since its rule is strict.
:::

:::readable Koan.Core.sub_propagatesPoison Koan.Core.sub_returnsOnDefined Koan.Core.sub_total Koan.Core.sub_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.subWith) (fingerprint := "9136765721111965231")
*Theorem: $`\mathsf{sub}` is lawful, with any flags.* For every width
$`w` and flags $`f`, under koan's execution rules,
$`\mathsf{sub}_w~f` propagates poison, returns a result on defined
operands, and is total and monotone. The reasons are those of
$`\mathsf{add}`: its rule is strict, never UB, gives a result on
$`0` and $`0`, and gives exactly one result on every two operands.
:::

:::readable Koan.Core.mul_propagatesPoison Koan.Core.mul_returnsOnDefined Koan.Core.mul_total Koan.Core.mul_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.mulWith) (fingerprint := "18194270545098045396")
*Theorem: $`\mathsf{mul}` is lawful, with any flags.* For every width
$`w` and flags $`f`, under koan's execution rules,
$`\mathsf{mul}_w~f` propagates poison, returns a result on defined
operands, and is total and monotone, for the reasons that
$`\mathsf{add}` is: its rule is strict, never UB, gives a result on
$`0` and $`0`, and gives exactly one result on every two operands.
:::
