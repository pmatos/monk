import VersoManual
import Koan.Core.CallCopyPlaces
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the declared effects of the copies of a call's aggregates, which renders `Koan.Core.CallCopyPlaces`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The declared effects of the copies of a call's aggregates: readable blocks" =>

:::moduleDocs (fingerprint := "8453481414516012948")
:::

:::readable Koan.Core.unmarked_of_touchesNoMemory Koan.Core.unmarked_of_noUB (fingerprint := "4540564927500173269")
*Theorems: a place that declares nothing holds no marker.* A pointer
place that declares that it touches no memory, or that it is never UB,
holds no marker of a copy.
:::

:::readable Koan.Core.pure_ok Koan.Core.slotRule_clean Koan.Core.byvalRule_clean Koan.Core.sretRule_clean (fingerprint := "5600660631539423729")
*Theorems: the copies give no poison.* An outcome of a computation that
returns at once is its value with the memories it started from. A
result's slot holds no poison; the argument a callee receives at a place
holds none when the caller's holds none; and the result a call gives at a
place holds none when its slot and the callee's result hold none.
:::

:::readable Koan.Core.placesIgnoreMemory Koan.Core.lawfulPlaces (fingerprint := "8490802194807492820")
*Theorems: the core's places are sound in their effects.* Wherever a run
names the core's memories, what a call does at a place that declares no
memory ignores the memories, and at a place that declares no UB it is
never UB, since such a place holds no marker of a copy and the call does
the default there; and no place gives poison on operands with none.
:::
