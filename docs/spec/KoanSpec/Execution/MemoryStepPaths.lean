import VersoManual
import Koan.Execution.MemoryStepPaths
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a run of ops with memory, one step
at a time, which renders `Koan.Execution.MemoryStepPaths` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "A run of ops with memory, one step at a time: readable blocks" =>

:::moduleDocs (fingerprint := "6736036522190394405")
:::

:::readable Koan.Func.memStepPath_iff (pin := Koan.Func.MemStepPath) (pin := Koan.Func.runOps) (pin := Koan.Ev.NotStuck) (fingerprint := "11561275792421117977")
*Theorem: the ways a step with memory goes on are its paths.* A path of
$`\mathrm{ops}_M(n + 1, f, E, o~o^*) \mathbin{@} S` that is not stuck is
exactly a path that the op $`o` goes on by, from $`S`, in one of the
{ref "The-koan-specification--Memory--The-ways-a-step-with-memory-goes-on"}[ways a step with memory goes on].
:::
