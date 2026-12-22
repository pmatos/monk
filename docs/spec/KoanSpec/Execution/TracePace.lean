import VersoManual
import Koan.Execution.TracePace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the fuel of a return, which renders
`Koan.Execution.TracePace` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The fuel of a return: readable blocks" =>

:::moduleDocs (fingerprint := "10785462848365297598")
:::

:::readable Koan.TraceEnd.RetPaced Koan.TraceEnd.RetPaced.after_step (fingerprint := "1221789922457837067")
*Definition: a paced return.* A return of a run of $`os` with $`n` steps of
fuel, that leaves $`k` after a marked trace of $`m` steps, is paced by
$`W` when $`k + m \le n`, $`0 < m`, and $`n + W \le k + W m + c + 1`,
where $`os` starts a chain of $`c` calls.

*Theorem.* After an op of one step, from ops that start no call, a paced
return stays paced, one step of fuel later.
:::

:::readable Koan.Func.traceOps_retPaced (fingerprint := "3402584256002147138")
*Theorem.* When every path of every op, of every external call and of
every rule that picks a callee shows
exactly one step, what a call does at the places of a signature shows
none, and $`W`
exceeds the length of every chain of calls of the module by at least two,
every return of a traced run of ops is paced by $`W`.
:::
