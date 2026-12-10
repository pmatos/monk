import VersoManual
import Koan.Execution.TraceExitAllowed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what is allowed once the innermost
frame is left, which renders `Koan.Execution.TraceExitAllowed`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Allowed once the innermost frame is left: readable blocks" =>

:::moduleDocs (fingerprint := "5226422682473149961")
:::

:::readable Koan.TAllowedExit Koan.TAllowedExit.of_someUB Koan.TAllowedExit.of_step (pin := Koan.TAllowed) (pin := Koan.TSomeUB) (fingerprint := "5908196983224948146")
*Definition and theorems: allowed once the innermost frame is left.* The
source allows a target's path at some budget as `TAllowed` says, with a
return in the traced state $`s` allowing one in $`s'` when
$`s \sqsubseteq s'` once the innermost frame of each is left. UB at some
budget after acts that a path first shows allows it, and a path that the
rest of a run allows is allowed by the whole, as for `TAllowed`.
:::

:::readable Koan.Func.traceCall_tAllowed (pin := Koan.TAllowedExit) (fingerprint := "7932559402682972598")
*Theorem: leaving a frame gives what is allowed.* When each path of the
target callee's ops, from $`s'` with a frame entered, is allowed by the
source's, from $`s` with a frame entered, once the innermost frame is left,
each path of the target callee in its frame from $`s'` is allowed by the
source's in its frame from $`s`: the call leaves that frame.
:::

:::readable Koan.Func.traceTail_of_call Koan.TAllowedExit.tailOfCall (pin := Koan.Func.traceTail) (pin := Koan.TAllowedExit) (fingerprint := "1345162928667936891")
*Theorems: a call from the state a tail call leaves.* With the default
hooks, each path of a call from the traced state with the caller's frame
left is a path of the tail call's callee in its caller's place, with its
frame then left (ADR-2026-11-09-1553; #53's stage 3b). So a call that
allows the tail call's callee's path with its frame left allows the
callee, in its caller's place, once the innermost frame is left.
:::
