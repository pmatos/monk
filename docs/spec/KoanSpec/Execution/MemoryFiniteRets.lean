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

:::moduleDocs (fingerprint := "14452182700999484134")
:::

:::readable Koan.Func.memOps_finitelyManyRets Koan.Func.memCall_finitelyManyRets (pin := Koan.Func.memOps) (fingerprint := "8809917241993881412")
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
:::
