import VersoManual
import Koan.Core.ArithLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on constant obligations, which renders
`Koan.Core.ArithLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Constant obligations: readable blocks" =>

:::moduleDocs (fingerprint := "14117250031365727171")
:::

:::readable Koan.Core.fconst_returnsOnDefined Koan.Core.fconst_total (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.Core.fconstValue) (fingerprint := "17399898251050298684")
*Theorem: a float $`\mathsf{const}` returns a result on defined operands,
and is total.* For every format $`\mathsf{float}\langle e,m \rangle` and
every vector $`v` of $`1+e+m` bits, $`\mathsf{const}_{e,m}~v` returns its
bits $`v` on its one operand vector, the empty one, as the integer
$`\mathsf{const}` below does, so it meets both obligations.
:::

:::readable Koan.Core.const_returnsOnDefined Koan.Core.const_total (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.Core.constValue) (pin := Koan.Core.Op.denote?) (pin := Koan.instDialectDenoteCoreDialectSetM) (fingerprint := "18083005336662534998")
*Theorem: $`\mathsf{const}` returns a result on defined operands, and is
total.* For every width $`w` and every vector $`c` of $`w` bits, under
koan's execution rules, $`\mathsf{const}_w~c`
{ref "The-koan-specification--Execution--Poison-classes"}[returns a result on defined operands]
and is {ref "The-koan-specification--Execution--Poison-classes"}[total].

$`\mathsf{const}_w~c` has no operands, so its only operand vector is the
empty one, $`()`, which holds no poison. On it, its
{ref "The-koan-specification--Execution--Arithmetic-rules"}[rule] ends in
one way, with the result $`c`:

$$`\mathrm{denote}_{\mathsf{const}_w~c}() = \{ \mathsf{ok}~(c) \}`

Here $`(c)` is the result vector whose one element is $`c`, as $`()` is
the empty one. That one way is the result on defined operands that the first obligation
asks for, and the outcome that totality asks for on every operand vector.
The section on
{ref "The-koan-specification--Execution--Core-poison-classes"}[core poison classes]
proves the other two obligations of $`\mathsf{const}` for any semantics;
these two depend on its rule, so they are proved here.
:::

:::readable Koan.Core.poison_returnsOnDefined Koan.Core.poison_total Koan.Core.poison_denote (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.Core.poisonValue) (pin := Koan.Core.Op.denote?) (pin := Koan.instDialectDenoteCoreDialectSetM) (fingerprint := "17661951872464632983")
*Theorem: $`\mathsf{poison}` returns a result on defined operands, and is
total.* For every width $`w`, under koan's execution rules,
$`\mathsf{poison}_w` returns a result on defined operands and is total
(ADR-2026-10-29-2006).

*Theorem: $`\mathsf{poison}` gives the poison of its type, and nothing
else.* For every width $`w`, the only way $`\mathsf{poison}_w` ends, on
its one operand vector, is with the poison of $`\mathsf{i}w`: no defined
value, and no UB.

$$`e \in \mathrm{denote}_{\mathsf{poison}_w}() \iff e = \mathsf{ok}~(\mathsf{poison})`

The result is poison, but the operands, of which there are none, hold no
poison, so this is a result on defined operands, which is all that the
obligation asks: it speaks of the operands, not of the result. The
obligations hold of many rules; the last theorem states which one
$`\mathsf{poison}` has, read in the set monad, so that a reader, or a
proof, can rely on it producing poison and only poison.
:::

:::readable Koan.Core.addValues_poison Koan.Core.addValues_isRefinedBy (pin := Koan.Core.addValues) (pin := Koan.PoisonOr.IsRefinedBy) (fingerprint := "4291915162462113964")
*Theorem: a poison operand of the sum gives poison.* For every width
$`N` and all $`a, b \in \llbracket \mathsf{i}N \rrbracket`, if
$`a = \mathsf{poison}` or $`b = \mathsf{poison}`, the
{ref "The-koan-specification--Execution--Arithmetic-rules"}[sum without flags]
$`a + b` is $`\mathsf{poison}`.

*Theorem: the sum of refined operands refines the sum.* For all
$`a, b, a', b' \in \llbracket \mathsf{i}N \rrbracket`, if
$`a \sqsubseteq a'` and $`b \sqsubseteq b'`, then
$`a + b \sqsubseteq a' + b'`.

Here $`a + b` is the sum modulo $`2^N` when both operands are values, and
poison otherwise, and $`\sqsubseteq` is the
{ref "The-koan-specification--Execution--Core-values"}[refinement of core values]:
poison is refined by every value, and a value only by itself. These are
the two facts that the next section's proofs that $`\mathsf{add}` is
lawful need of the sum, stated here with the rule they are about.
:::
