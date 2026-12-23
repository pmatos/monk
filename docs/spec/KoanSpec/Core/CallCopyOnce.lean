import VersoManual
import Koan.Core.CallCopyOnce
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the copies of a call's aggregates having one outcome, which renders `Koan.Core.CallCopyOnce`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The copies of a call's aggregates have one outcome: readable blocks" =>

:::moduleDocs (fingerprint := "1553472249536987843")
:::

:::readable Koan.Core.copyUnits_determinate Koan.Core.copyLenRule_determinate Koan.Core.copyAlloc_determinate (fingerprint := "165757203906334040")
*Theorems: copies and allocations.* From given memories, a copy of units
has one outcome: the fault of its load, or the outcome of the store of the
units the load gives. So does a copy or a move of a defined length, and a
fresh stack allocation of a layout's shape, or its UB when the run does
not know the layout.
:::

:::readable Koan.Core.slotRule_determinate Koan.Core.byvalRule_determinate Koan.Core.sretRule_determinate (fingerprint := "130669041424101891")
*Theorems: the three rules.* A result's slot, the argument a callee
receives and the result a call gives each have one outcome from given
memories, at every place, marked or not.
:::

:::readable Koan.Core.memHooksDeterminate Koan.Core.ordinary_memHooksDeterminate Koan.Core.entersOnce (fingerprint := "8973375839749895636")
*Theorems: the core's calls enter once.* What a call of the core does at
the places of a signature, its copies of `byval` arguments and `sret`
results, is determinate, wherever a run names the core's memories, under
the full rules and under the rules where assembly has no computation. So
two entries of a core call on the same arguments, from the same state,
give the callee the same environment and end in the same state, in the
layer of marked traces: the guard that relates equal configurations asks
this.
:::
