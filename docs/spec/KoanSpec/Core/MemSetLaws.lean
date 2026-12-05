import VersoManual
import Koan.Core.MemSetLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the fill obligations, which
renders `Koan.Core.MemSetLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Fill obligations: readable blocks" =>

:::moduleDocs (fingerprint := "2884582284663102063")
:::

:::readable Koan.Core.setUnit_isRefinedBy Koan.Core.replicate_isRefinedBy (pin := Koan.Core.setUnit) (fingerprint := "3264474044608433217")
*Theorems: the units of a refining value refine.* If $`v \sqsubseteq v'`
then $`\mathrm{setunit}_u(v) \sqsubseteq \mathrm{setunit}_u(v')`: a
poison unit is refined by every unit, and a defined value refines only
itself. So $`n` copies of the one refine $`n` copies of the other, unit
by unit.
:::

:::readable Koan.Core.memSet_denote (pin := Koan.Core.memSetRule) (fingerprint := "7976803648264737328")
*Theorem: $`\mathsf{memset}` runs by its rule.* With memory,
$`\mathsf{memSet}_N~o~V~W` on the destination $`p`, the value $`v` and the
length $`l` runs the
{ref "The-koan-specification--Memory--Fill-rules"}[rule]
$`\mathrm{memset}_{V,W,N}(p, v, l)`.
:::

:::readable Koan.Core.setLenRule_cases Koan.Core.memSetRule_cases Koan.Core.memSet_ownRuleHas (pin := Koan.Core.setLenRule) (pin := Koan.OwnRuleHas) (fingerprint := "4482147159892778398")
*Theorems: the cases of the rule.* The rule of a defined length ends in
one of three ways: it returns no result at once, it is UB, or it is a
store with no result. So a property holds of it when it holds of those
three. A property holds of the whole rule when it holds of the rule of
every defined length and a choice of bits keeps it; and it holds of what
the op runs by its own rule when it holds of the rule on every operand
vector.
:::

:::readable Koan.Core.memSet_writesNot Koan.Core.memSet_readsNot Koan.Core.memSet_allocatesNot (pin := Koan.WritesNot) (pin := Koan.ReadsNot) (pin := Koan.AllocatesNot) (pin := Koan.Core.Op.effects) (fingerprint := "17346899865661955161")
*Theorems: a fill touches only its own memory.* For every memory $`x`
other than $`\rho(N)`, the memory it declares that it writes,
$`\mathsf{memSet}_N~o~V~W` writes no unit of $`x`; and for every memory
$`x`, its own included, it does not read $`x` and neither allocates nor
frees in $`x`. Each holds of a store, of returning at once and of UB, and
a choice keeps it.
:::

:::readable Koan.Core.memSet_memTotal Koan.Core.memSet_finitelyMany (pin := Koan.MemTotal) (pin := Koan.FinitelyMany) (fingerprint := "1008777721844755754")
*Theorems: a fill has an outcome, and finitely many.* From any memories,
$`\mathsf{memSet}_N~o~V~W`
{ref "The-koan-specification--Memory--Totality-with-memory"}[has an outcome],
and it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many]:
at most one that ends for each length, and a poison length chooses one of
$`2^W`.
:::

:::readable Koan.Core.setLenRule_refines Koan.Core.memSet_memMonotone (pin := Koan.StateRefinedBy) (pin := Koan.MemMonotone) (fingerprint := "6174817073752706250")
*Theorems: a fill is monotone.* On the same length, a pointer and a value
that refine others give a rule that refines the others': a poison pointer
with a length other than 0 is UB, which every outcome refines, and on
equal pointers the units of the one value refine those of the other, so
the store refines from refining memories. So $`\mathsf{memSet}_N~o~V~W` is
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[monotone with memory]:
a defined length refines only itself, and a poison length may choose the
value that refines it.
:::
