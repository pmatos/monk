import VersoManual
import Koan.Execution.MemoryChoiceLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on choices in the state layer, which
renders `Koan.Execution.MemoryChoiceLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Choices in the state layer: readable blocks" =>

:::moduleDocs (fingerprint := "356194375193481566")
:::

:::readable Koan.SetM.statePure_lift Koan.SetM.stateUB_lift (fingerprint := "13616766531227940111")
*Theorems: returning and UB are lifts.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, returning a value and UB are the lifts of returning it and
of UB in the set monad.
:::

:::readable Koan.SetM.stateChoose_apply Koan.SetM.chooseBind_apply (pin := Koan.instMonadChoiceStateT) (fingerprint := "11693162779931555552")
*Theorems: how a choice ends.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, a choice of $`w` bits from the state $`S` ends with some
bits $`b` and the state $`S`, and never in UB. So a choice of $`w` bits
then $`f` ends from $`S` as $`f(b)` ends from $`S`, for some bits $`b`.
:::

:::readable Koan.HasOutcome.chooseBind Koan.FinitelyMany.chooseBind (pin := Koan.HasOutcome) (pin := Koan.FinitelyMany) (fingerprint := "11774346734827750426")
*Theorems: a choice keeps an outcome, and finitely many.* A choice then
$`f` {ref "The-koan-specification--Memory--Totality-with-memory"}[has an outcome]
when $`f(b)` has one for every $`b`, and it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many]
when each $`f(b)` has: $`w` bits take $`2^w` values.
:::

:::readable Koan.WritesNot.chooseBind Koan.AllocatesNot.chooseBind Koan.ReadsNot.chooseBind (pin := Koan.WritesNot) (pin := Koan.AllocatesNot) (pin := Koan.ReadsNot) (fingerprint := "5456977912175448222")
*Theorems: a choice touches no memory.* For every memory $`x`, a choice
then $`g` meets each
{ref "The-koan-specification--Memory--Memory-obligations"}[obligation]
that $`g(b)` meets for every $`b`: it writes no unit of $`x`, it neither
allocates nor frees in $`x`, and it does not read $`x`. The choice reads
nothing, so the run from the memories with $`x` replaced may make the same
choice.
:::

:::readable Koan.StateRefinedBy.chooseBind Koan.StateRefinedBy.chooseBind_left (pin := Koan.StateRefinedBy) (fingerprint := "8540404394806883451")
*Theorems: choices refine.* A choice then $`f'` refines a choice then
$`f` when $`f'(b)` refines $`f(b)` for every $`b`. And a computation
$`c'` refines a choice then $`f` when it refines $`f(b)` for some $`b`:
the choice may give $`b`. So a poison operand chosen as bits is refined by
the defined value that the choice may give.
:::
