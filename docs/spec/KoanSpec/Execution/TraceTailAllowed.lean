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

:::moduleDocs (fingerprint := "6547059938173957260")
:::

:::readable Koan.Func.traceOps_tAllowed_tail (pin := Koan.TCfg.Guard) (pin := Koan.TAllowedExit) (fingerprint := "15710055544047114265")
*Theorem: every return and UB of a target's tail call, allowed.* Every
return and UB of a proper tail call of the target is allowed by the
source's run of the same op, with traced states compared as they are or,
with the default at the places of the functions that run,
once the innermost frame is left, from a pair of the guard $`G`, when every run of
the target at a smaller budget is, what a call does at the places of a
signature is monotone, and the hooks do the default at the places of both modules' functions
wherever the tail call reaches a black box (#293): either the source's rule that picks the
callee hits UB first, or the source tail-calls the same symbol on
arguments that the target's refine, which is the guard's tail clause, and
its callee allows the target's. The callee keeps the frame it enters in
its caller's place (#53's stage 3b): the same function is allowed by the
induction from the entry that the guard pairs, and a black box, which
speaks of a whole call, once that frame is left.
:::
