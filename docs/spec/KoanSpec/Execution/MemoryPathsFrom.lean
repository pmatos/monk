import VersoManual
import Koan.Execution.MemoryPathsFrom
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the paths of a run with memory, which renders
`Koan.Execution.MemoryPathsFrom` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Paths of a run with memory: readable blocks" =>

:::moduleDocs (fingerprint := "12859056667209336653")
:::

:::readable Koan.runFrom_liftExcept_bind Koan.runFrom_lift_bind Koan.runFrom_bindRun Koan.Func.callWith_bind_runFrom (pin := Koan.runFrom) (pin := Koan.Ev.NotStuck) (fingerprint := "18428263457201386262")
*Theorems: paths of a sequence, from given memories.* Read
{ref "The-koan-specification--Memory--How-a-run-with-memory-ends"}[from the memories S],
a path of a run of ops that starts with a check of the interpreter, and is
not stuck, goes on from the value that the check holds, from $`S`. One that
starts with a computation $`c` of the state layer goes on from a result
$`a` of $`c(S)` with the memories $`T` it ends with, or ends in UB where
$`c(S)` does. One that starts with a run of ops $`x`, and goes on by $`K`,
which runs out of fuel when $`x` does, goes on by $`K` from a return of
$`x` with the memories $`T` it ends with, or ends where $`x` runs out of
fuel or hits UB. One that starts with a
{ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] enters the callee, and goes
on as the callee's body, run in a frame of its own, then $`K`, from $`S`.
:::

:::readable Koan.runFrom_ret_iff Koan.runFrom_exh_iff Koan.runFrom_ub_iff (pin := Koan.Result.withState) (fingerprint := "11022296117084982313")
*Theorems: how a run of ops ends, with or without its memories.* A run of
ops from $`S`, read with the memories its returns end with, returns
$`((a, T), k)` exactly when, read from $`S`, it ends with the return
$`(a, k)` and the memories $`T`; it runs out of fuel exactly when it ends
so with some memories; and it hits UB exactly when it does.
:::

:::readable Koan.Func.memOps Koan.Func.memCall (fingerprint := "15520145715546498897")
*Definitions: a run of ops with memory, and a call's run once its callee
is entered.*
$`\mathrm{ops}_M(n, f, E, o^*) \mathbin{@} S` is the interpreter's run of
the ops $`o^*` of $`f` in the state layer, with $`n` steps, in the
environment $`E`, read from the memories $`S`: each return carries the
values, the memories it ends with, and the steps it leaves.
$`\mathrm{call}_M(n, g, w^*, o^*) \mathbin{@} S` is what a call of $`g` on
the values $`w^*` does once $`g` is entered at the ops $`o^*` of its entry
block, read from $`S`: the slots of its results, made from $`S`; then, in a
new frame, the arguments that $`g` receives for $`w^*`, the run of $`o^*`
on them, and on each return the results that the call gives, each return
leaving the frame
({ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[where a call starts its callee]).
:::

:::readable Koan.Func.memTail (pin := Koan.MonadFrame) (pin := Koan.instMonadFrameStateT) (pin := Koan.Func.tailBody) (fingerprint := "12884258921833760422")
*Definition: a tail call, with memory.*
$`\mathrm{tail}_M(n, g, w^*, o^*) \mathbin{@} S` is the run of a proper
tail call of $`g` on the values $`w^*` in its caller's place
(ADR-2026-11-09-1553): from $`\mathrm{enter}(\mathrm{exit}(S))`, the
caller's frame left and a fresh one entered, the callee receives what each
of $`w^*` becomes at its parameter's place, and its ops $`o^*` run on
those values. The callee keeps that frame when it returns, for the call
that began the chain of tail calls to leave (#260).
:::

:::readable Koan.Func.run_memOps_zero Koan.Func.run_memOps_nil (pin := Koan.Func.runOps) (pin := Koan.Ev.NotStuck) (fingerprint := "15135032291133788690")
*Theorems: no fuel, and no op left.* From any memories, a run with no
fuel runs out of fuel, and only so; a block with no op left is stuck.
:::
