import VersoManual
import Koan.Execution.TraceTruncateTail
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on truncating a traced tail call, which renders
`Koan.Execution.TraceTruncateTail` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Truncating a traced tail call: readable blocks" =>

:::moduleDocs (fingerprint := "16242677052012671220")
:::

:::readable Koan.Func.traceOps_cut_pickExh Koan.Func.traceOps_cut_tail (pin := Koan.Func.TTailsAt) (fingerprint := "15635387494900359063")
*Theorems: cutting a tail call.* With no step left for the call, the rule
that picks the callee runs out of fuel: the path of the run with one step
of fuel that ends there cuts each longer path that goes on after the
rule's step and, when it returns, has shown a step after it and is paced.
A path of a proper tail call with $`j` more steps of fuel that is not
stuck is cut to a path of the run with $`n + 1`, from the same environment
and traced state, when each run at a smaller budget is cut so, every path
of every op shows exactly one step, the place that gives the callee its
arguments shows none, and $`W` exceeds the length of every
chain of calls of the module by at least two: the callee runs in the
caller's place, so its run with $`j` more steps is cut as a smaller
budget's run is.
:::
