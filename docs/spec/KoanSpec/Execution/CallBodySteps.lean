import VersoManual
import Koan.Execution.CallBodySteps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the steps a call's body shows, whatever runs its ops, which renders
`Koan.Execution.CallBodySteps` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The steps a call's body shows, whatever runs its ops: readable blocks" =>

:::moduleDocs (fingerprint := "12320564955975829298")
:::

:::readable Koan.Func.callBody_ret_ticks Koan.Func.CallPath.ticks Koan.Func.tailBody_ticks (fingerprint := "3320714685945366202")
*Theorems: a call shows its callee's steps.* When what a call does at the
places of a signature shows no step, a call's body that returns shows as
many steps as its callee's ops do, and so does each way that it ends, and a
tail call's body, whatever runs the ops.
:::
