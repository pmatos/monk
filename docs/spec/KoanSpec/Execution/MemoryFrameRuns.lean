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

:::moduleDocs (fingerprint := "13581389099740921794")
:::

:::readable Koan.Func.memCall_ahead Koan.Func.memCall_left_le Koan.Func.memOps_exhausted_down Koan.Func.memCall_exhausted_down Koan.Func.memCall_eq_default (pin := Koan.Ahead) (pin := Koan.LeavesAtMost) (fingerprint := "16246570535017506852")
*Theorems: a call with memory, at every budget.* A call with memory, once
its callee is entered, gives back at most the fuel it was given, and with
$`j` more steps of fuel it is ahead of the call with fewer, from the same
memories: the places of a signature take no fuel. A run of ops with memory
that runs out of fuel with $`j` more steps runs out of fuel with fewer,
from the same memories: it takes the same path, and runs out sooner; and so
does a call, whose callee's ops are the only part of it that runs out of
fuel. When the callee's places do the default, the call from $`S` is the
run of its ops from $`\mathrm{enter}(S)`, each return
$`((\vec{w}, T), k)` leaving the frame as
$`((\vec{w}, \mathrm{exit}(T)), k)`.
:::

:::readable Koan.Func.memTail_ahead Koan.Func.memTail_left_le (pin := Koan.Func.memTail) (pin := Koan.Ahead) (pin := Koan.LeavesAtMost) (fingerprint := "2311143236941305467")
*Theorems: a tail call, at every budget.* A proper tail call runs its
callee in its caller's place (ADR-2026-11-09-1553): from $`S`, from
$`\mathrm{enter}(\mathrm{exit}(S))`, the caller's frame left and a fresh
one entered, the callee receives its arguments through their places, which
take no fuel, and its ops run on them. The callee keeps that frame when it
returns, for the call that began the chain to leave (#260). So, as the run
of its ops, it gives back at most the fuel it was given, and with $`j` more
steps of fuel it is ahead of the run with fewer.
:::

:::readable Koan.Func.memCall_ub_default Koan.Func.memCall_ret_default Koan.Func.memTail_ub_default Koan.Func.memTail_ret_default (pin := Koan.Func.memCall) (pin := Koan.Func.memTail) (fingerprint := "2398608100082124993")
*Theorems: the ends of a call's run, and of a tail call's.* When the callee's places do the default, a call with memory hits UB only where its
callee's ops, run from the memories with a frame entered, hit UB, and
returns what they return, with the frame left. With the default there, a tail call hits UB only where its callee's ops, run from the memories with the
caller's frame left and a fresh one entered, hit UB, and returns what they
return.
:::
