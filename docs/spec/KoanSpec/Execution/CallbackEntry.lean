import VersoManual
import Koan.Execution.CallbackEntry
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on entering a function with callbacks, which renders
`Koan.Execution.CallbackEntry` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Entering a function with callbacks: readable blocks" =>

:::moduleDocs (fingerprint := "12014965192744054330")
:::

:::readable Koan.CallInteraction.enter_iff Koan.CallInteraction.enter_exh_iff Koan.CallInteraction.enter_of_enters_ub Koan.CallInteraction.enter_iff_default (fingerprint := "8715695840839874402")
*Theorems: a dispatch is a call's body.* A dispatch to a function of the
module enters it at its entry block's ops: each path that does not get
stuck is a way that the call's body ends, with the ops run with callbacks.
It runs out of fuel exactly where the ops do after one of the call's
entries, and UB of the ops after one of the entries is UB of the dispatch.
When the callee's places do the default, its paths are those of the ops from the traced
state with a frame entered and the callee's environment of `Func.enter`,
each leaving the frame.
:::

:::readable Koan.CallInteraction.Entry Koan.CallInteraction.entry_allowed (fingerprint := "8653066631248817557")
*An unchanged function's entry guard.* An entry guard pairs each of the
source's entries of a function, after what the call does at the places of
its signature, with each of the target's that it refines, in the frame
guard. A guarded dispatch then allows each path of the target's, when what
a call does at the places of a signature is monotone, and the callee's
ops in the source allow the target's from each guarded pair of entries,
with traced states compared as they are or, with the default at the places of the functions that run, once
the frame is left.
:::

:::readable Koan.CallInteraction.TailEntry Koan.CallInteraction.tail_entry_allowed (fingerprint := "11484231591927837245")
*An unchanged function's tail entry guard.* A tail entry guard pairs each
of the source's entries of a function in its caller's place with each of
the target's that it refines. A guarded tail call's callee, in its caller's
place, then allows each path of the target's, once the innermost frame is
left, when what a call does at the places of a signature is monotone and
the callee's ops in the source allow the target's from each guarded
pair.
:::
