import VersoManual
import Koan.Execution.MemoryFrameRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on runs in a call's frame, with memory, which renders
`Koan.Execution.MemoryFrameRuns` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Runs in a call's frame, with memory: readable blocks" =>

:::moduleDocs (fingerprint := "14670127355671322777")
:::

:::readable Koan.Func.memCall_eq Koan.Func.memCall_ahead Koan.Func.memCall_left_le Koan.Func.memOps_exhausted_down (pin := Koan.Ahead) (pin := Koan.LeavesAtMost) (fingerprint := "2043625446729837880")
*Theorems: a run in a call's frame, at every budget.* A run in a call's
frame from $`S` is the run of its ops from $`\mathrm{enter}(S)`, each
return $`((\vec{w}, T), k)` leaving the frame as
$`((\vec{w}, \mathrm{exit}(T)), k)`. So, as the run of its ops, it gives
back at most the fuel it was given, and with $`j` more steps of fuel it is
ahead of the run with fewer. A run with memory that runs out of fuel with
$`j` more steps runs out of fuel with fewer, from the same memories: it
takes the same path, and runs out sooner.
:::

:::readable Koan.Func.memTail_eq Koan.Func.memTail_ahead Koan.Func.memTail_left_le (pin := Koan.Func.memTail) (pin := Koan.Ahead) (pin := Koan.LeavesAtMost) (fingerprint := "2076576822705930256")
*Theorems: a tail call's callee, at every budget.* A proper tail call's
callee runs in its caller's place (ADR-2026-11-09-1553): from $`S`, it is
the run of its ops from $`\mathrm{enter}(\mathrm{exit}(S))`, the caller's
frame left and a fresh one entered, each return $`((\vec{w}, T), k)`
leaving the callee's frame and entering an empty one, as
$`((\vec{w}, \mathrm{enter}(\mathrm{exit}(T))), k)`, for the caller's
frame to leave. So, as the run of its ops, it gives back at most the fuel
it was given, and with $`j` more steps of fuel it is ahead of the run with
fewer.
:::

:::readable Koan.Func.memCall_ub Koan.Func.memCall_ret Koan.Func.memTail_ub Koan.Func.memTail_ret (pin := Koan.Func.memCall) (pin := Koan.Func.memTail) (fingerprint := "1420866495412680489")
*Theorems: the ends of a call's run, and of a tail call's.* A run in a
call's frame hits UB only where its ops, run from the memories with a
frame entered, hit UB, and returns what they return, with the frame left.
A tail call's callee hits UB only where its ops, run from the memories
with the caller's frame left and a fresh one entered, hit UB, and returns
what they return.
:::
