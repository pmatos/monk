import VersoManual
import Koan.Core.MemoryRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on core functions with memory, which
renders `Koan.Core.MemoryRuns` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Core functions with memory: readable blocks" =>

:::moduleDocs (fingerprint := "12042557299202642546")
:::

:::readable Koan.Core.lawfulDialectTotal Koan.Core.memHooksDefault (fingerprint := "2728854085728796195")
*Theorem: the core dialect is lawful in its totality.* Each core op with no callee is
{ref "The-koan-specification--Memory--Totality-with-memory"}[total with memory],
at every layout and naming: it is total in the set monad, and it is
{ref "The-koan-specification--Memory--The-core___s-rules-with-memory"}[tied],
or it is $`\mathsf{alloca}`, a load, a store, $`\mathsf{fieldaddr}`,
$`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, a copy, a move, a fill, $`\mathsf{ptr\_expose}`
or $`\mathsf{ptr\_from\_int}`, total with memory by its own rule
({ref "The-koan-specification--Memory--Stack-allocation-obligations"}[stack allocation obligations],
{ref "The-koan-specification--Memory--Load-obligations"}[load obligations],
{ref "The-koan-specification--Memory--Store-obligations"}[store obligations],
{ref "The-koan-specification--Memory--Field-address-obligations"}[field address obligations],
{ref "The-koan-specification--Memory--Global-address-obligations"}[global address obligations],
{ref "The-koan-specification--Memory--Copy-and-move-obligations"}[copy and move obligations],
{ref "The-koan-specification--Memory--Fill-obligations"}[fill obligations],
{ref "The-koan-specification--Memory--Pointers-as-integers-obligations"}[pointers as integers obligations]).

A call of the core does the default at the places of a signature, wherever
a run names the core's memories: no slot, and each argument and result as
it is. So its places are total with memory. The copies of $`\mathsf{byval}`
and $`\mathsf{sret}` (#53) will replace this.
:::


:::readable Koan.Core.lawfulDialectMemPoison (fingerprint := "1311094158278838893")
*Theorem: the core dialect is lawful in its poison with memory.* Each valid
core op instance that propagates poison
{ref "The-koan-specification--Memory--Poison-obligations-with-memory"}[propagates it with memory]
and returns a result on some defined operands with memory, at every layout
and naming of the core's memories: it meets both in the set monad, and it
is tied, or it is $`\mathsf{alloca}`, a load, a store, $`\mathsf{fieldaddr}`,
$`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, a copy, a move, a fill or
$`\mathsf{ptr\_from\_int}`, which meets both by its own rule. A
poison value of each valid core type is refined by every value of the
type.
:::

:::readable Koan.Core.funcRuns Koan.Core.funcRuns_of_no_reachable_assembly (pin := Koan.Func.memRuns) (fingerprint := "2207412202742225757")
A core function starts in the memory initialized by its own symbol table. At a given fuel budget, an entry that can reach assembly ranges over all admissible worlds, choosing a consistent keyed oracle for the complete run. An entry that cannot reach assembly has exactly its ordinary memory runs. To observe divergence, the complete-world semantics chooses the world before considering all budgets.
:::

:::readable Koan.Core.Op.liftsSetM_of_terminator Koan.Core.Op.memMonotone_of_noAssembly (pin := Koan.Core.Op.liftsSetM) (pin := Koan.Core.Op.monotone_all) (fingerprint := "5954938367454074982")
Core terminators that run by their own rule, those with no callee, lift
their set rules into the memory interpreter. Each ordinary
operation without a callee is monotone in its operands and memory. A reachable
assembly instruction additionally compares its typed request, readable
allocations and write capabilities.
:::

:::readable Koan.Core.inModuleAt_of_inModule Koan.Core.inModuleAt_of_valid (pin := Koan.Core.inModule_of_valid) (pin := Koan.Func.InModule.inModuleAt_of_tied) (fingerprint := "17857788261643645456")
*Theorems: a core function that runs within a module runs within it with
memory.* For every core module $`M`, every core function $`f` that
{ref "The-koan-specification--Execution--Core-functions-with-calls"}[runs within M],
and every layout and naming of the core's memories, $`f` runs within $`M`
with memory, since the exit of every core op is tied, and a tail call that
picks its callee picks, with memory, only a function that the module can
call in its place. So does every core
function {ref "The-koan-specification--Validation--The-general-rules"}[valid]
in the context of $`M`.
:::

:::readable Koan.Core.fuelMonotone Koan.Core.neverStuck Koan.Core.progress Koan.Core.runsWell (pin := Koan.Core.RunsWell) (fingerprint := "13584757154459122809")
*Theorem: the runs with memory of every core function are fuel-monotone.*
For every core module $`M`, every function $`f`, every vector $`v^*` of
values of its parameter types and every layout and naming of the core's
memories, the runs with memory of $`f` on $`v^*` are fuel-monotone, calls
and recursion included, as the runs with memory of
{ref "The-koan-specification--Memory--Runs-with-memory-at-every-budget"}[every function]
are.

*Theorem: every function of a valid core module runs well with memory.*
If moreover $`M` is valid and $`f` is a function of $`M`, those runs have
no stuck path and have an outcome at every budget, so they
{ref "The-koan-specification--Execution--The-tracer-subset"}[run well],
calls and recursion included. Every function of $`M` runs within $`M`
with memory, and the core dialect is lawful in its totality.
:::

:::readable Koan.Core.runsWell_of_local Koan.Core.callFree_runsWell Koan.Core.callFree_fuelMonotone Koan.Core.callFree_progress Koan.Core.callFree_neverStuck (pin := Koan.Core.CallFree) (fingerprint := "13314113022296639549")
*Theorem: every valid core function that runs within itself runs well with
memory.* For every core module $`M`, every core function $`f` valid in the
context of $`M` that
{ref "The-koan-specification--Execution--Progress-with-jumps-and-loops"}[runs within itself],
every vector $`v^*` of values of its parameter types and every layout and
naming of the core's memories, the runs with memory of $`f` on $`v^*` run
well, jumps and loops included.

*Theorem: every valid core function without calls runs well with memory.*
For every core module $`M`, every core function $`f` without a
$`\mathsf{call}` op valid in the context of $`M`, every vector $`v^*` of
values of its parameter types and every layout and naming of the core's
memories, the runs with memory of $`f` on $`v^*` run well, jumps and loops
included. So each of the three holds on its own for every function without
calls of a valid core module. $`f`
{ref "The-koan-specification--Execution--Core-functions-without-calls"}[runs within itself],
each of its terminators is tied, and each of its ops is total with memory,
so the theorems on
{ref "The-koan-specification--Memory--Progress-and-no-stuck-path-with-memory___-without-calls"}[progress with memory without calls]
apply. Only $`f` need be valid, not its module.
:::

:::readable Koan.Core.tracer_runsWell Koan.Core.tracer_fuelMonotone Koan.Core.tracer_progress Koan.Core.tracer_neverStuck (pin := Koan.Core.InTracer) (fingerprint := "14017355574401744725")
*Theorem: every function of the tracer subset in a valid core module runs
well with memory.* For every valid core module $`M`, every function $`f`
of $`M` in the
{ref "The-koan-specification--Execution--The-tracer-subset"}[tracer subset],
every vector $`v^*` of values of its parameter types and every layout and
naming of the core's memories, the runs with memory of $`f` on $`v^*` run
well, and so each of the three holds on its own. $`f` runs straight, so it
runs within itself, and the theorems on progress with memory without calls
apply.
:::
