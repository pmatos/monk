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

:::moduleDocs (fingerprint := "12358498836229168134")
:::

:::readable Koan.TAllowedExit Koan.TAllowedExit.of_someUB Koan.TAllowedExit.of_step Koan.TAllowedExit.after (pin := Koan.TAllowed) (pin := Koan.TSomeUB) (fingerprint := "8406294932242177239")
*Definition and theorems: allowed once the innermost frame is left.* The
source allows a target's path at some budget as `TAllowed` says, with a
return in the traced state $`s` allowing one in $`s'` when
$`s \sqsubseteq s'`, or, when a condition $`Q` holds, when
$`s \sqsubseteq s'` once the innermost frame of each is left. A black box
speaks of traced states only once the frame is left, and only when the places of the functions that run do the default,
which $`Q` then says (#293): a call that copies a result out
of the callee's frame, as an `sret` result is (#53), needs the frame's
units, which a frame, left, no longer shows. UB at some
budget after acts that a path first shows allows it, and a path that the
rest of a run allows is allowed by the whole, as for `TAllowed`, and so
is one that the rest of a run allows after acts that refine the target's
first ones.
:::

:::readable Koan.Func.traceCall_tAllowed (pin := Koan.TAllowedExit) (fingerprint := "10884337211507774741")
*Theorem: leaving a frame gives what is allowed.* When each path of the
target callee's ops, from $`s'` with a frame entered, is allowed by the
source's, from $`s` with a frame entered, once the innermost frame is left,
each path of the target callee in its frame from $`s'` is allowed by the
source's in its frame from $`s`: the call leaves that frame. The callee's
paths are compared with traced states as they are, or, with the default
hooks, once the frame is left. This asks that what a call does at the
places of a signature be monotone, which makes what it gives as results
monotone once the frame is left; and each entry of the source's call that
the target's refines is compared with it.
:::

:::readable Koan.Func.traceTail_tAllowed (pin := Koan.TAllowedExit) (fingerprint := "4963733918031779756")
*Theorem: a tail call allowed by a tail call.* Each return and UB of a tail
call in the target is allowed by the source's, once the innermost frame is
left, on arguments that the target's refine and from a traced state that
the target's refines, when the places of a call are monotone in the traced
layer and the callee's ops from each entry of the source's allow those of
each of the target's entries that it refines.
:::

:::readable Koan.Func.traceTail_of_call Koan.TAllowedExit.tailOfCall (pin := Koan.Func.traceTail) (pin := Koan.TAllowedExit) (fingerprint := "16358810103279391895")
*Theorems: a call from the state a tail call leaves.* With the default
hooks, each path of a call from the traced state with the caller's frame
left is a path of the tail call's callee in its caller's place, with its
frame then left (ADR-2026-11-09-1553; #53's stage 3b). So a call that
allows the tail call's callee's path with its frame left allows the
callee, in its caller's place, once the innermost frame is left.
:::
