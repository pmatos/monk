import VersoManual
import Koan.Execution.TraceCut
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on truncated paths and cuts, which renders
`Koan.Execution.TraceCut` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Truncated paths and cuts: readable blocks" =>

:::moduleDocs (fingerprint := "1303280311536257595")
:::

:::readable Koan.TraceEnd.Truncated Koan.TraceEnd.Cut (fingerprint := "1386531306168762017")
*Definition: a cut.* A path $`e` of a run of $`os` with $`n` steps of fuel
is the path with the marked trace $`t` _truncated_ when $`e` runs out of
fuel after $`t_0 \preceq t`, with $`\mathrm{ticks}(t_0) \le n`, and either
$`t_0 = t` or $`n \le W \, \mathrm{ticks}(t_0) + c` for a chain of $`c`
calls that $`os` starts. $`e` is the _cut_ of a path $`e'` of the run with
$`j` more steps when it is the same return, leaving $`j` fewer, if $`e'`
returns and leaves at least $`j`; the same UB; or $`e'` truncated.
:::

:::readable Koan.TraceEnd.Truncated.after Koan.TraceEnd.Truncated.call Koan.TraceEnd.Cut.after_step Koan.TraceEnd.Truncated.picked Koan.TraceEnd.Cut.pickExh Koan.TraceEnd.Truncated.tail Koan.TraceEnd.Truncated.tailPicked Koan.TraceEnd.Cut.tail Koan.TraceEnd.Cut.tailPicked (fingerprint := "1792393919580052640")
*Theorems.* A truncated path, after the trace $`t`, is truncated, at a
budget and from ops whose chain bound the fuel that $`t` took. A truncated
path of a callee, its frame left, is a truncated path of the call one step
of fuel later, when the trace is the callee's or the callee spent its fuel
on its steps. A cut after an op of one step, from ops that start no call,
is a cut one step of fuel later. A truncated path of a callee that its op
picked, its frame left, after the acts $`t_0` of the rule that picked it,
is a truncated path of the call two steps of fuel later. A rule that
picks a callee, with no step left for the call, runs out of fuel after
$`t_0`, a cut of one step.
A path of a tail call's callee truncated, its frame left and an empty one
entered, is a path of the tail call truncated, one step of fuel later, or
two after a rule that picked the callee, for any trace that the callee's
starts, when either the trace is the callee's or its fuel was spent on its
steps. A cut of such a path is a cut of the tail call, from ops that start
a call of the callee's entry block when the callee is named, and from ops
that start no call when it is picked.
:::

:::readable Koan.TraceEnd.Cut.notStuck (fingerprint := "18383446153195972886")
*Theorem.* A cut is not stuck.
:::
