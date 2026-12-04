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

:::moduleDocs (fingerprint := "12198100493772052218")
:::

:::readable Koan.Gpu.coreGpu_lawfulEffects Koan.Gpu.coreGpu_lawfulTotal Koan.Gpu.coreGpu_lawfulMonotone Koan.Gpu.coreGpu_lawfulMemPoison (fingerprint := "14408073380307166169")
*Theorems: the sum is lawful.* At every work-item, the sum of the core and
`gpu` is lawful in its effects, its totality, its monotonicity and its
poison with memory, since both sides are and `gpu` accepts each type that
the core accepts.
:::

:::readable Koan.Gpu.memMonotone_all (fingerprint := "13592772380030725366")
*Theorem: every op of the sum is monotone with memory.* Each op of `gpu`
is monotone with memory at every width (the section on work-group
allocation). So each op of the sum that runs by its own rule, a terminator or an op with no
callee, is monotone with memory at every width, valid or not: a core op by
the core's guarantee, and an op of `gpu` by its own.
:::

:::readable Koan.Gpu.isRefinedBy_refl Koan.Gpu.isRefinedBy_trans Koan.Gpu.memOpsMonotone (fingerprint := "299790305518170657")
*Theorems: refinement in the sum, and monotone functions.* Refinement of
values of the sum is reflexive and transitive, since the core's is and
`gpu` has no type of its own. At every work-item, layout and naming of the
memories, each op of every function of the sum that runs by its own rule
is monotone with memory, by the theorem above.
:::

:::readable Koan.Gpu.inModule_of_valid Koan.Gpu.memPickMonotone_all Koan.Gpu.inModuleAt_of_valid (fingerprint := "16436056553552134394")
*Theorems: a valid function of the sum runs within its module.* A core op
of the sum is valid when the core can write the function's result types
and the op obeys the core's rule over the symbols whose types are all the
core's. So a valid `call` resolves to a definition or declaration of its table accepting its operand and result types, `ret` returns the function's result types, and the core's jumps
keep to their successors. An op of `gpu` is no terminator and calls no
function. So a valid function of the sum runs within its module, and,
since each of its terminators is the core's and is tied, it runs within it
with memory, wherever a run names the sum's memories.
An indirect call in the core dialect resolves in the current module table. Its selection remains monotone after lifting it into the sum.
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

:::readable Koan.Gpu.args_isRefinedBy (fingerprint := "12958737751551378049")
*Theorem: refined arguments.* At every work-item, wherever a run names the
sum's memories, on arguments that refine others, the observable runs with
memory of every function of every module of the sum, the module of a nested
table included, refine its observable runs on those others, calls and
recursion included.
:::

:::readable Koan.Gpu.opsFinite_gpu Koan.Gpu.opsFinite (fingerprint := "689191536049784427")
*Theorems: the sum's ops have finitely many outcomes.* Each op of `gpu` has
one outcome with memory, at every layout and naming: a question its
results, and an allocation its one allocation. So each op of the sum
that runs by its own rule has finitely many outcomes with memory, a core
op by the core's own count.
:::

:::readable Koan.Gpu.opsIgnoreMemory_gpu Koan.Gpu.opsIgnoreMemory (fingerprint := "5303339163761317919")
*Theorems: the sum's ops ignore the memories where they touch none.* At
every layout and naming, a question of `gpu` declares no memory effect,
runs by its rule in the set monad and keeps the memories, so it ignores
them; `gpu.work_group_alloca` declares an allocation in the memory of its
result, so it is not asked to. So each op of the sum that runs by its own
rule and declares no memory effect ignores the memories, a core op by the
core's own guarantee. This is what the congruence for a callee that
reaches no memory asks of the ops (`KoanTest.GpuG0Runs`).
:::

:::readable Koan.Gpu.replaceBody_isRefinedBy_of_from (fingerprint := "12516144056846977988")
*Theorem: congruence in the callee.* At every work-item, wherever a run
names the sum's memories, let $`t` be a table of a valid module $`M` and
$`g` a function of $`t`. Replace the body of $`g` in $`M.\mathrm{nest}(t)`
with one under which $`g`, run in the new module from given memories,
refines $`g` in the old. Then every function of $`t` is refined with memory
in the new module, calls and recursion included. It asks for no budget,
whatever the parameter types of $`g` and whatever its new body does to the
memories.
:::

:::readable Koan.Gpu.caller_isRefinedBy_of_from (fingerprint := "3192698917502280200")
*Theorem: the callers.* Under the hypotheses of congruence in the callee
from given memories, every function of $`t` other than $`g`, a caller of
$`g` or not, is refined with memory by itself in the module with $`g`'s new
body.
:::

:::readable Koan.Gpu.replaceBody_isRefinedBy Koan.Gpu.caller_isRefinedBy (fingerprint := "15251369773138023827")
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
:::
