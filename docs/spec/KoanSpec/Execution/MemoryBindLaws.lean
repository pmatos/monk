import VersoManual
import Koan.Execution.MemoryBindLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on sequences in the state layer, which
renders `Koan.Execution.MemoryBindLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Sequences in the state layer: readable blocks" =>

:::moduleDocs (fingerprint := "7330042434549365606")
:::

:::readable Koan.SetM.stateBind_apply (fingerprint := "10951369289354289221")
*Theorem: how a sequence ends.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, the sequence $`c \mathbin{>\!\!>\!\!=} f` ends from the
state $`S` with $`e` when $`c` ends from $`S` with a result $`a` and a
state $`S_1`, and $`f(a)` ends from $`S_1` with $`e`; or in UB, for the
reason that $`c` ends in UB from $`S`.
:::

:::readable Koan.HasOutcome.bind Koan.FinitelyMany.bind (pin := Koan.HasOutcome) (pin := Koan.FinitelyMany) (fingerprint := "14346811407717253350")
*Theorems: the outcomes of a sequence.* When $`c` and every $`f(a)`
{ref "The-koan-specification--Memory--Totality-with-memory"}[have an outcome],
so does $`c \mathbin{>\!\!>\!\!=} f`: $`c` ends in UB, which the sequence
does too, or with a result, from which $`f` has an outcome. When they have
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many],
so does the sequence: each of its results is one of $`f`'s, after one of
$`c`'s finitely many.
:::

:::readable Koan.WritesNot.bind Koan.AllocatesNot.bind (pin := Koan.WritesNot) (pin := Koan.AllocatesNot) (fingerprint := "7154748716897149661")
*Theorems: a sequence touches what its parts touch.* When neither $`c`
nor any $`f(a)` writes a unit of the memory $`x`, the sequence writes
none: the contents of $`x` before it are a prefix of those after $`c`,
which are a prefix of those after it. When neither allocates nor frees in
$`x`, the sequence does neither.
:::

:::readable Koan.StateRefinedBy.bind (pin := Koan.StateRefinedBy) (fingerprint := "15320478575130765761")
*Theorem: a sequence refines another when its parts do.* When $`c'`
refines $`c` with results related by $`r`, and, for results $`a`, $`a'`
related by $`r`, $`f'(a')` refines $`f(a)` with results related by $`r'`,
then $`c' \mathbin{>\!\!>\!\!=} f'` refines $`c \mathbin{>\!\!>\!\!=} f`
with results related by $`r'`, from memories that
{ref "The-koan-specification--Memory--Refining-memories"}[refine] others.
:::
