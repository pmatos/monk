import VersoManual
import Koan.Execution.MemoryCallPlaces
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what a call does at a signature's
places, with memory, which renders `Koan.Execution.MemoryCallPlaces`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What a call does at a signature's places, with memory: readable blocks" =>

:::moduleDocs (fingerprint := "15795074070719670053")
:::

:::readable Koan.enterArgs_memTypes Koan.leaveResults_memTypes (fingerprint := "17541003201336261311")
*Theorems: the places keep their types.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer], from
any state, every list of arguments that a callee receives for the values
$`w^*` has the types of $`w^*`, and every list of results that a call
gives for $`w^*` has their types, whatever the dialect's places do: each
place gives a value of its own type.
:::

:::readable Koan.HooksHaveOutcome.resultSlots Koan.HooksHaveOutcome.enterArgs Koan.HooksHaveOutcome.leaveResults (pin := Koan.HooksHaveOutcome) (fingerprint := "16539023380655217525")
*Theorems: the places in order have an outcome.* When each of a dialect's
places, $`\mathrm{resultSlot}`, $`\mathrm{enterArg}` and
$`\mathrm{leaveResult}`, has an outcome from any state on every input
({ref "The-koan-specification--Memory--Totality-with-memory"}[totality with memory]),
so do making a call's result slots, giving its callee its arguments and
giving its results, from any state.
:::

:::readable Koan.StateRefinedBy.of_ub Koan.StateRefinedBy.of_ok (pin := Koan.StateRefinedBy) (fingerprint := "11567447097130163475")
*Theorems: reading a refinement of the state layer.* Let the computation
$`c'` refine $`c` in the
{ref "The-koan-specification--Memory--Monotonicity-with-memory"}[state layer],
relating values by $`r`, and let the state $`S'` refine $`S`. If $`c'`
hits UB from $`S'`, $`c` hits UB from $`S`. If $`c'` gives $`a'` with the
state $`T'` from $`S'`, then $`c` hits UB from $`S`, or gives some $`a`
with some $`T` from $`S`, where $`r~a~a'` holds and $`T'` refines $`T`.
:::

:::readable Koan.HooksStateMonotone.resultSlots Koan.HooksStateMonotone.enterArgs Koan.HooksStateMonotone.leaveResults (pin := Koan.HooksStateMonotone) (fingerprint := "8415155838318214323")
*Theorems: the places in order, refined with memory.* Let a dialect's
places be monotone in the state layer: from states that refine others,
$`\mathrm{resultSlot}` refines itself with the same slot, and
$`\mathrm{enterArg}` and $`\mathrm{leaveResult}`, on a value that refines
another, refine themselves on the other, with the same slot. Then, from
states that refine others, the slots a call makes refine the slots it may
make from the others, and the arguments that its callee receives and the
results that it gives, on values that refine others, refine those it gives
on the others, each with a state that refines the other's.
:::

:::readable Koan.NoStuck.fromState_callBody Koan.HasPath.fromState_callBody Koan.MemReturnsTypes.callBody Koan.NoStuck.fromState_tailBody Koan.HasPath.fromState_tailBody (fingerprint := "12690972105070694180")
*Theorems: a call with memory, once its callee is entered.* Let a way of
running a body be given, and read what a call does once its callee is
entered
({ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[the places of a signature, then the body])
from given memories.

* No path of the call is
  {ref "The-koan-specification--Memory--Progress-and-no-stuck-path___-with-memory"}[stuck]
  when no path of the callee's body is, on any arguments of the call's
  types and from any memories: the places neither check a type nor are
  stuck.
* The call has a path from any memories when its places have an outcome
  from any memories and the callee's body has a path on any arguments of
  the call's types, from any memories.
* The call returns values of the types $`r^*` when the callee's body does,
  on any arguments: the results it gives have the types of the values the
  body returns.
The same holds of a tail call's hop.
:::
