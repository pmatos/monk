import VersoManual
import Koan.Gpu.Runs
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the runs of the core and `gpu`, which
renders `Koan.Gpu.Runs` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Runs of the core and gpu: readable blocks" =>

:::moduleDocs (fingerprint := "178854409537653398")
:::

:::readable Koan.Gpu.coreGpu_lawfulEffects Koan.Gpu.coreGpu_lawfulTotal Koan.Gpu.ordinary_lawfulMonotone Koan.Gpu.coreGpu_lawfulMemPoison (fingerprint := "17319549193693015608")
At every work-item, the sum is lawful in its effects, totality and poison propagation with memory. Its restriction to ordinary instructions also preserves memory monotonicity.
:::

:::readable Koan.Gpu.ordinary_memMonotone (fingerprint := "9316318093638388733")
Each ordinary instruction of the sum preserves memory refinement at every work-item when its own semantics runs.
:::

:::readable Koan.Gpu.isRefinedBy_refl Koan.Gpu.isRefinedBy_trans Koan.Gpu.ordinary_memOpsMonotone (fingerprint := "8194465732514098366")
Value refinement for the sum is reflexive and transitive. The ordinary rules of each core or GPU instruction are monotone.
:::

:::readable Koan.Gpu.inModule_of_valid  Koan.Gpu.inModuleAt_of_valid (fingerprint := "8325728237136166787")
*Theorems: a valid function of the sum runs within its module.* A core op
of the sum is valid when the core can write the function's result types
and the op obeys the core's rule over the symbols whose types are all the
core's. So a valid `call` names a function of the module whose type is the call's, `ret` returns the function's result types, and the core's jumps
keep to their successors. An op of `gpu` is no terminator and calls no
function. So a valid function of the sum runs within its module, and,
since each of its terminators is the core's and is tied, it runs within it
with memory, wherever a run names the sum's memories.
:::

:::readable Koan.Gpu.fuelMonotone Koan.Gpu.progress Koan.Gpu.neverStuck (fingerprint := "6493496520403515112")
*Theorems: every function of each table runs well.* At every work-item,
wherever a run names the sum's memories, the runs with memory of every
function of every module of the sum are fuel-monotone. For each table $`t`
of a valid module $`M`, its own or that of a module nested in it at any
depth, each function of $`t`, run in $`M.\mathrm{nest}(t)` on any
arguments, has an outcome at every budget, and no path of its run is
stuck, calls and recursion included. These are the core's guarantees of
progress, for the sum, and for a device module's kernels.
:::

:::readable Koan.Gpu.args_isRefinedBy (fingerprint := "14543955071731016328")
Refining the arguments refines the observed memory runs of a function whose reachable code is assembly-free, including kernels of nested tables.
:::

:::readable Koan.Gpu.opsFinite_gpu Koan.Gpu.ordinary_opsFinite (fingerprint := "5121915337817805372")
GPU extension operations have finitely many results per operation. The ordinary rules of the combined dialect also have finitely many outcomes at fixed inputs and state.
:::

:::readable Koan.Gpu.opsIgnoreMemory_gpu Koan.Gpu.ordinary_opsIgnoreMemory (fingerprint := "15056569646730113574")
A GPU operation whose effects touch no memory preserves memory and its result is independent of memory contents. The combined dialect retains that property for ordinary instructions.
:::

:::readable Koan.Gpu.replaceBody_isRefinedBy_of_from (fingerprint := "18165091419033171962")
*Theorem: congruence in the callee.* At every work-item, wherever a run
names the sum's memories, let $`t` be a table of a valid module $`M` and
$`g` a function of $`t`. Replace the body of $`g` in $`M.\mathrm{nest}(t)`
with one under which $`g`, run in the new module from given memories,
refines $`g` in the old. Then every function of $`t` is refined with memory
in the new module, calls and recursion included. It asks for no budget,
whatever the parameter types of $`g` and whatever its new body does to the
memories.

The theorem asks that $`f`, $`g` and their replacements reach no
inline assembly (`AssemblyFreeReplacement`).
:::

:::readable Koan.Gpu.caller_isRefinedBy_of_from (fingerprint := "3257225255993245279")
*Theorem: the callers.* Under the hypotheses of congruence in the callee
from given memories, every function of $`t` other than $`g`, a caller of
$`g` or not, is refined with memory by itself in the module with $`g`'s new
body.

The theorem asks that $`f`, $`g` and their replacements reach no
inline assembly (`AssemblyFreeReplacement`).
:::

:::readable Koan.Gpu.replaceBody_isRefinedBy Koan.Gpu.caller_isRefinedBy (fingerprint := "5671334270138105021")
*Theorems: congruence for a callee that reaches no memory.* At every
work-item, wherever a run names the sum's memories, let $`t` be a table of
a valid module $`M` and $`g` a function of $`t` that reaches no memory in
$`M.\mathrm{nest}(t)`. Replace its body with one under which $`g` reaches
no memory in the new module and, run with memory there, refines $`g` in the
old. Then every function of $`t` is refined with memory in the new module,
calls and recursion included, and every function other than $`g` is
refined by itself. It asks for no budget and nothing of the parameter types
of $`g`: every op of the sum has finitely many outcomes and ignores the
memories where it touches none.

The theorem asks that $`f`, $`g` and their replacements reach no
inline assembly (`AssemblyFreeReplacement`).
:::
