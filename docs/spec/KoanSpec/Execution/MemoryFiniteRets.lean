import VersoManual
import Koan.Execution.MemoryFiniteRets
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on finitely many returns with memory, which renders
`Koan.Execution.MemoryFiniteRets` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Finitely many returns with memory: readable blocks" =>

:::moduleDocs (fingerprint := "16327217520326040211")
:::

:::readable Koan.Func.memOps_finitelyManyRets Koan.Func.memCall_finitelyManyRets Koan.HooksFinite.resultSlots Koan.HooksFinite.enterArgs Koan.HooksFinite.leaveResults Koan.Func.memCall_finitelyManyRets_of Koan.Func.memTail_finitelyManyRets_of (pin := Koan.Func.memOps) (fingerprint := "17255654371717105809")
*Theorems: a run at one budget returns finitely many things.* When the ops
of the dialect have finitely many outcomes, the run of ops
$`\mathrm{ops}_M(n, f, E, o^*) \mathbin{@} S` returns finitely many things,
for every function, environment, ops and memories, and so does a callee in
its frame. The proof is by strong induction on $`n`, following
{ref "The-koan-specification--Memory--The-ways-a-step-with-memory-goes-on"}[the ways a step goes on]:
an op that runs by its own rule goes on in finitely many ways, each into a
rest with fewer steps; a callee returns finitely many things at $`n`, each
followed by a rest with at most $`n` steps; a proper tail call's callee
returns what its ops return, at fewer steps.

When a dialect's places of a signature have finitely many outcomes, so do
making a call's result slots, giving its callee its arguments and giving
its results. So a call at one budget, once its callee is entered, returns
finitely many things from given memories when its callee's ops return
finitely many things from any environment and memories: finitely many
slots, then finitely many arguments, then finitely many results for each
return.
A tail call returns in finitely many ways too, when its argument places
have finitely many outcomes and its callee's ops return in finitely many
ways.
:::
