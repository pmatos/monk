import VersoManual
import Koan.Gpu.InModule
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on how a valid function of the core and
`gpu` runs within its module, which renders `Koan.Gpu.InModule`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Runs within the module: readable blocks" =>

:::moduleDocs (fingerprint := "18234697189362780635")
:::

:::readable Koan.Gpu.inModule_of_valid  Koan.Gpu.inModuleAt_of_valid (fingerprint := "8325728237136166787")
*Theorems: a valid function of the sum runs within its module.* A core op
of the sum is valid when the core can write the function's result types
and the op obeys the core's rule over the symbols whose types are all the
core's. So a valid `call` resolves to a definition or declaration of its table accepting its operand and result types, a valid `tail_call` to a function of its table that takes its operands and gives the caller's result types, `ret` returns the function's result types, and the core's jumps
keep to their successors. An op of `gpu` is no terminator and calls no
function. So a valid function of the sum runs within its module, and,
since the exit of each of its terminators is the core's and is tied, it runs within it
with memory, wherever a run names the sum's memories.
:::
