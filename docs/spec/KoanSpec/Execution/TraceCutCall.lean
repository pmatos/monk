import VersoManual
import Koan.Execution.TraceCutCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on cutting a traced call through its hooks, which renders
`Koan.Execution.TraceCutCall` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Cutting a traced call through its hooks: readable blocks" =>

:::moduleDocs (fingerprint := "12974467245055241680")
:::

:::readable Koan.TraceEnd.Truncated.after_zero Koan.TraceEnd.Truncated.exit Koan.TraceEnd.Truncated.append_of_bound Koan.TraceEnd.Cut.after_zero (pin := Koan.TraceEnd.Truncated) (pin := Koan.TraceEnd.Cut) (fingerprint := "3487875105521255513")
*Theorems: truncation and cuts around a place.* A truncated path, after a
trace of no step, is truncated after it, and so is it with its frame left.
A path truncated from a trace whose steps took all of its fuel is truncated
from any trace that this one starts. A cut, after a trace of no step, is a
cut.
:::

:::readable Koan.Func.traceCall_paced Koan.Func.traceCall_cut Koan.Func.traceTail_cut (pin := Koan.HooksNoStep) (fingerprint := "11869954537674458665")
*Theorems: a call cut as its callee's ops are.* A call runs its hooks
around its callee's ops. When the hooks show no step, a return of a call is
paced as its ops' is, and the call's path with more fuel is cut to one with
less as its callee's ops are: the hooks before the ops take the same paths
in both runs, from the same traced state; a return of the ops in both runs
gives its results the same way; and when the ops run out of fuel only in
the shorter run, the call does too, before giving its results, after the
fuel that the ops spent on their steps. A tail call runs only the hook that
gives its callee its arguments, and is cut as its callee's ops are when
that hook shows no step.
:::
