import VersoManual
import Koan.Execution.MemoryCallsAt
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the callee of a call, with memory, which renders
`Koan.Execution.MemoryCallsAt` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The callee of a call, with memory: readable blocks" =>

:::moduleDocs (fingerprint := "16015275913960936451")
:::

:::readable Koan.Func.MemCallsAt.le Koan.Func.MemCallsAt.up Koan.Func.MemCallsAt.down Koan.Func.MemCallsAt.at Koan.Func.MemCallsAt.picked_of_lt (pin := Koan.Func.MemCallsAt) (fingerprint := "17481732599071768892")
*Theorems: the steps of a call, with memory.* As for the
{ref "The-koan-specification--Execution--The-callee-of-a-call"}[call of an op]
in the set monad, a call with memory leaves its callee $`n'` steps with
$`n' \le n \le n' + 1`; with $`j` more steps after the op, it leaves $`j`
more, from the same memories; with $`j` fewer, $`j` fewer, unless the
callee is picked and no step is left for the call; it is the same call at
every budget that leaves it $`m` steps; and a call that leaves fewer steps
than its op picks its callee.
:::
