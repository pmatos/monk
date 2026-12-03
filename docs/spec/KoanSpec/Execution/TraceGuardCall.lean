import VersoManual
import Koan.Execution.TraceGuardCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Selecting the source call at callee entry: readable blocks" =>

:::moduleDocs (fingerprint := "12757860242385505067")
:::

:::readable Koan.TCfg.Guard.call (fingerprint := "5028946826719504401")
*Theorem.* Suppose the target enters a defined function and the source has
a call with refining arguments, trace and state. The guard selects one such
source call. When both lookups find the same function, the entered frames
belong to the guard. When the bodies differ, the selected arguments and
states meet the old function's black-box entry condition.
:::

:::readable Koan.TraceCallsRefined.callee_allowed (fingerprint := "6930939368462634037")
*Theorem: a callee, allowed.* A return or UB of a call's callee in the
target, in its frame, is allowed at some budget by the source's callee in
its frame, on arguments and from a traced state that the target's refine:
the same function, when its run of ops from a frame entered is allowed
by induction from its guarded entry, or a traced black box whose entry
condition holds for the selected call.
:::
