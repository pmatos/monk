import VersoManual
import Koan.Execution.TraceGuardCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Selecting the source call at callee entry: readable blocks" =>

:::moduleDocs (fingerprint := "5829787010356659906")
:::

:::readable Koan.TCfg.Next.tAllowed (fingerprint := "8572288874411693299")
*Theorem: the step, then the path.* When a step of a frame goes from
$`c` to $`c_1` after acts that the target's $`t'` refine, each path of the
target that $`c_1`'s run allows, after $`t'`, is allowed by $`c`'s run,
the traced states compared once the innermost frame is left: the step,
then the path, with the step's fuel added to the budget and, for
a callee that returns, its steps left added to the return's.
:::

:::readable Koan.TCfg.Guard.call (fingerprint := "17017735821624289751")
*Theorem.* Suppose the target enters a defined function and the source has
a call with refining arguments, trace and state. The guard selects one such
source call. When both lookups find the same function, the entered frames
belong to the guard. When the bodies differ, the selected arguments and
states meet the old function's black-box entry condition.
:::

:::readable Koan.TraceCallsRefined.callee_allowed (fingerprint := "4778432239775750094")
*Theorem: a callee, allowed.* When what a call does at the places of a
signature is monotone, and gives results monotone once the frame is left,
a return or UB of a call's callee in the
target, in its frame, is allowed at some budget by the source's callee in
its frame, on arguments and from a traced state that the target's refine:
the same function, when its run of ops from a frame entered is allowed,
once that frame is left, by induction from its guarded entry, or a traced black box whose entry
condition holds for the selected call.
:::
