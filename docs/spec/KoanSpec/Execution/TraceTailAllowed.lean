import VersoManual
import Koan.Execution.TraceTailAllowed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a traced tail call, allowed, which renders
`Koan.Execution.TraceTailAllowed` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A traced tail call, allowed: readable blocks" =>

:::moduleDocs (fingerprint := "6958591903249711770")
:::

:::readable Koan.Func.traceTail_iff_call (pin := Koan.Func.traceTail) (fingerprint := "15254896073678679371")
*Theorem: a tail call's callee is a call's callee, moved.* A proper tail
call's callee, in its caller's place, ends as a call of it from the traced
state with the caller's frame left, an empty frame then entered on each
return that does not hit UB (ADR-2026-11-09-1553).
:::

:::readable Koan.TAllowed.tailOfCall (pin := Koan.TAllowed) (fingerprint := "5508047444659748373")
*Theorem: allowed as a call, allowed as a tail call.* A path allowed by a
call of a callee from the traced state with its caller's frame left, an
empty frame then entered, is allowed by the callee in its caller's place:
entering a frame keeps refinement.
:::

:::readable Koan.Func.traceOps_tAllowed_tail (pin := Koan.TCfg.Guard) (fingerprint := "11868068801421190198")
*Theorem: every return and UB of a target's tail call, allowed.* Every
return and UB of a proper tail call of the target is allowed by the
source's run of the same op, from a pair of the guard $`G`, when every
run of the target at a smaller budget is: either the source's rule that
picks the callee hits UB first, or the source tail-calls the same symbol
on arguments that the target's refine, which is the guard's tail clause,
and its callee allows the target's.
:::
