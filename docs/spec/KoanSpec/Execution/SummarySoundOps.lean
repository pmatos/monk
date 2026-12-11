import VersoManual
import Koan.Execution.SummarySoundOps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the ops' soundness, which renders
`Koan.Execution.SummarySoundOps` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The ops leave out what a summary leaves out: readable blocks" =>

:::moduleDocs (fingerprint := "6896798510519551496")
:::

:::readable Koan.Func.mem_allOps Koan.Func.enter_ops Koan.Operation.call?_of (fingerprint := "18005750881926106339")
*Theorems: the ops that a run runs.* An op of a block of a function is
one of its ops at any depth. A function that starts its run starts with
the ops of one of its blocks, with its parameters bound to its arguments.
An op that is not a terminator and names the callee $`c` calls $`c`.
:::

:::readable Koan.Module.memOps_notUB Koan.Module.memOps_clean (pin := Koan.NoUB) (pin := Koan.Func.memOps) (fingerprint := "12032240383239416079")
*Theorems: the ops of a function leave out what its summary leaves out,
with memory.* Let every function of $`M` be valid, and let $`s` name the
function $`f` of $`M`. Run its ops with memory, in the state layer over the
set monad, from any of its ops on, from any memories, at any budget:

* if $`\mathsf{mayUB} \notin \mathrm{sum}_M(s)`, and each valid op that
  runs by its own rule and leaves out may-UB never ends in UB from any
  memories, no run ends in UB;
* if $`\mathsf{mayPoison} \notin \mathrm{sum}_M(s)`, the environment is
  clean, and each valid op with no callee that leaves out may produce
  poison gives no poison on operands with none, from any memories, every
  list of values that the run returns is clean.

The proof is by induction on the budget, for every function of $`M` at
once, from any memories, one
{ref "The-koan-specification--Memory--The-ways-a-step-with-memory-goes-on"}[step with memory]
at a time. An op that runs by its own rule leaves out each effect that the
summary leaves out, so the hypothesis covers it. A call to a declaration,
and an op that picks its callee, count as every effect, so a summary that
leaves out may-UB rules them out. A call runs its callee,
whose summary is below its caller's, with less fuel, from the memories its
caller reached with a new frame entered, so the induction covers the
callee's run, recursion included; a tail call runs its callee, whose
summary is below its caller's too, from the memories with the caller's
frame left and a fresh one entered. For poison, the run keeps its
environment clean.
:::
