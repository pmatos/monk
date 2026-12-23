import VersoManual
import Koan.Execution.CallBodyPaths
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a call's body, one place at a time, whatever runs its ops, which renders
`Koan.Execution.CallBodyPaths` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A call's body, one place at a time, whatever runs its ops: readable blocks" =>

:::moduleDocs (fingerprint := "17207958782422634297")
:::

:::readable Koan.Func.CallPath Koan.Func.callBody_iff Koan.Func.tailBody_iff (fingerprint := "11570528288578874427")
*The ways a call's body ends.* Whatever runs the callee's ops, a call's
body, once the callee is entered at its entry block's ops, ends in one of
the ways that `Func.CallPath` names: UB while it gives a result its slot,
UB while it gives the callee its arguments, a run of the callee's ops that
ends without returning, or a return whose results get their slots and whose
frame is left. A tail call's body ends by UB while it gives the callee its
arguments in the caller's place, or as the callee's ops do from there.
:::

:::readable Koan.Func.callBody_exh_iff Koan.Func.callBody_of_enters_ub Koan.Func.tailBody_exh_iff Koan.Func.tailBody_of_enters_ub (fingerprint := "1363441238096262965")
*Theorems: running out of fuel and UB in the callee.* A call's body runs
out of fuel exactly where the callee's ops do after one of the call's
entries, the entry's acts first and the frame then left. UB of the callee's
ops after one of the entries is UB of the call's body. So for a tail call's
body, whose callee keeps its frame.
:::
