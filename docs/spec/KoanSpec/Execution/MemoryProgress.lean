import VersoManual
import Koan.Execution.MemoryProgress
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on progress with memory, which renders
`Koan.Execution.MemoryProgress` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Progress and no stuck path, with memory: readable blocks" =>

:::moduleDocs (fingerprint := "16556381410533779801")
:::

:::readable Koan.Module.memTail_noStuck Koan.Module.calls_memNoStuck (pin := Koan.Module.tailTyped) (pin := Koan.Module.tailCallable) (fingerprint := "17491181142876323967")
*Theorem: in a module whose functions are all valid and run within it with
memory, the run from any op of any of its functions, from any memories, has
no stuck path.* Let every function of the module $`M` be valid in a module
context $`C` and run within $`M` with memory, for a dialect whose ops have
a semantics in the state layer. Take any budget $`n`, function $`f` of
$`M`, block $`b` of $`f`, index $`i` less than the number of ops of $`b`,
environment $`E` that holds every value in scope at the op at index $`i`
of $`b`, and memories $`S`. Let $`o^*` be the ops of $`b` from index $`i`
on. Then:

$`\mathrm{run}_M(n, f, E, o^*) \mathbin{@} S` has no stuck path.

Here $`\mathrm{run}_M(n, f, E, o^*)` is the interpreter's run of the ops
$`o^*` in the state layer, and $`\cdot \mathbin{@} S` reads it
{ref "The-koan-specification--Memory--How-a-run-with-memory-ends"}[from the memories S].

The proof is the one of
{ref "The-koan-specification--Execution--Progress-with-calls"}[progress with calls],
by induction on $`n`, for every function of $`M` at once and from every
memories. Each step goes on from the memories that the step before it
ended with, which the induction covers. A call runs its callee from the
memories with a new frame entered, and the caller goes on, after the frame
is left, from the memories that the callee's return ends with; the callee
returns values of the call's result types, whatever it did to the
memories. An op that picks its callee runs its rule from the memories it
starts from, and calls the symbol it picks, which the module can call,
from the memories the rule ends with. A proper tail call runs its callee,
a function that the module can tail-call, from the memories with the
caller's frame left and a fresh one entered, so no tail call is stuck
either (ADR-2026-11-09-1553).
:::
