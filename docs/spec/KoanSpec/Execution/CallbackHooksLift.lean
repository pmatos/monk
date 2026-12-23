import VersoManual
import Koan.Execution.CallbackHooksLift
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on hooks lifted from memory in a run with callbacks, which renders `Koan.Execution.CallbackHooksLift`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Hooks lifted from memory in a run with callbacks: readable blocks" =>

:::moduleDocs (fingerprint := "3243907585138369283")
:::

:::readable Koan.CallbackWorld.mark_mapActs_liftMem Koan.CallbackWorld.TraceHooksLift.marked Koan.CallbackWorld.CallbackHooksLaws.ofLift (fingerprint := "5729280525373220519")
*Theorems: lifted hooks in a run with callbacks.* A computation with
memory, lifted onto the traced state, its acts mapped and marked as
showing nothing, is the lift itself. So hooks that a dialect's traced
layer lifts from memory are lifted from memory in a run with callbacks
too; and, when their rules with memory are monotone, they meet what the
theorems on runs with callbacks ask of them: they show nothing, and they
are monotone.
:::
