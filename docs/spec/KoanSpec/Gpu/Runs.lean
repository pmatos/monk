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

:::moduleDocs (fingerprint := "16226164344590213427")
:::

:::readable Koan.Gpu.coreGpu_lawfulEffects Koan.Gpu.coreGpu_lawfulTotal Koan.Gpu.coreGpu_lawfulMemPoison (fingerprint := "195552342925287075")
At every work-item, the sum is lawful in its effects, totality and poison propagation with memory.
:::

:::readable Koan.Gpu.isRefinedBy_refl Koan.Gpu.isRefinedBy_trans Koan.Gpu.ordinary_memOpsMonotone (fingerprint := "8194465732514098366")
Value refinement for the sum is reflexive and transitive. The ordinary rules of each core or GPU instruction are monotone.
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

:::readable Koan.Gpu.args_isRefinedBy (fingerprint := "336722535325014582")
Refining the arguments refines the observed memory runs of a function whose reachable code is assembly-free, including kernels of nested tables.
:::

:::readable Koan.Gpu.opsFinite_gpu Koan.Gpu.ordinary_opsFinite (fingerprint := "5121915337817805372")
GPU extension operations have finitely many results per operation. The ordinary rules of the combined dialect also have finitely many outcomes at fixed inputs and state.
:::

:::readable Koan.Gpu.opsIgnoreMemory_gpu Koan.Gpu.ordinary_opsIgnoreMemory (fingerprint := "15056569646730113574")
A GPU operation whose effects touch no memory preserves memory and its result is independent of memory contents. The combined dialect retains that property for ordinary instructions.
:::

:::readable Koan.Gpu.replaceBody_isRefinedBy_of_from (fingerprint := "13716847694434811460")
*Theorem: congruence in the callee.* At every work-item, wherever a run
names the sum's memories, let $`t` be a table of a valid module $`M` and
$`g` a function of $`t`. Replace the body of $`g` in $`M.\mathrm{nest}(t)`
with one under which $`g`, run in the new module from given memories,
refines $`g` in the old. Then every function of $`t` is refined with memory
in the new module, calls and recursion included. It asks for no budget,
whatever the parameter types of $`g` and whatever its new body does to the
memories.

The theorem asks that $`f`, $`g` and their replacements reach no
inline assembly (`AssemblyFreeReplacement`). Until a black box can speak
of a tail call (#293), it also asks that no function of the module hold a
$`\mathsf{byval}` or $`\mathsf{sret}` marker (`Core.copyFree`): a chain of
tail calls that reaches a black box gives its results at the places of the
function whose call began it.
:::

:::readable Koan.Gpu.caller_isRefinedBy_of_from (fingerprint := "12463749315499982301")
*Theorem: the callers.* Under the hypotheses of congruence in the callee
from given memories, every function of $`t` other than $`g`, a caller of
$`g` or not, is refined with memory by itself in the module with $`g`'s new
body.

The theorem asks that $`f`, $`g` and their replacements reach no
inline assembly (`AssemblyFreeReplacement`). Until a black box can speak
of a tail call (#293), it also asks that no function of the module hold a
$`\mathsf{byval}` or $`\mathsf{sret}` marker (`Core.copyFree`): a chain of
tail calls that reaches a black box gives its results at the places of the
function whose call began it.
:::

:::readable Koan.Gpu.replaceBody_isRefinedBy Koan.Gpu.caller_isRefinedBy (fingerprint := "8981354434012566007")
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
inline assembly (`AssemblyFreeReplacement`). Until a black box can speak
of a tail call (#293), it also asks that no function of the module hold a
$`\mathsf{byval}` or $`\mathsf{sret}` marker (`Core.copyFree`): a chain of
tail calls that reaches a black box gives its results at the places of the
function whose call began it.
:::
