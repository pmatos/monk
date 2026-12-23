import VersoManual
import Koan.Gpu.Trace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the traced runs of the core and `gpu`, which renders
`Koan.Gpu.Trace` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The traced runs of the core and gpu: readable blocks" =>

:::moduleDocs (fingerprint := "13235239096091024334")
:::

:::readable Koan.Gpu.coreGpu_instInhabitedAnswer Koan.Gpu.event_isRefinedBy_refl Koan.Gpu.event_isRefinedBy_trans (fingerprint := "6148549746686832779")
*Events at a work-item.* The sum inherits a default answer. Its events
refine themselves, and successive refinements compose.
:::

:::readable Koan.Gpu.opVolatile Koan.Gpu.traceAgree Koan.Gpu.coreVal_ofSum Koan.Gpu.opLiftsMem Koan.Gpu.opExitPickLift Koan.Gpu.opFollowsMem Koan.Gpu.nonterminator_of_volatile Koan.Gpu.opVolatile_of_picked Koan.Gpu.traceOpMonotone Koan.Gpu.traceOpsMonotone Koan.Gpu.opsTraceFinite (fingerprint := "10757750112980707584")
*Theorems.* Each ordinary op lifts the memory rule on its side of the
dialect sum. A volatile operation injects its results and ordered acts from the core. Only the stored value contributes to its grant agreement. Every genuine world-free end has a silent counterpart. A volatile operation is never a terminator, and never picks its callee, so the core's indirect call lifts its memory rule for picking. Calls to declarations inherit the core's monotonicity on
equal ordered escapes and its finite branching at fixed world answers.
:::

:::readable Koan.Gpu.traceHooksLift Koan.Gpu.traceHooksLaws Koan.Gpu.traceHooksDefaultOn (fingerprint := "8993473196642429980")
*Theorems: the sum's places in the traced layer.* The sum runs the core's
$`\mathsf{byval}` and $`\mathsf{sret}` copies in the traced layer by
lifting their rules with memory, as `gpu` lifts its defaults. So its places
show nothing, have finitely many outcomes and are monotone, and they do the
default at the places of functions with no such marker.
:::

:::readable Koan.Gpu.trace_args_isRefinedBy Koan.Gpu.trace_args_isRefinedBy_world (fingerprint := "3028934985797582229")
*Refined arguments.* At each work-item, refining arguments give refining
observable runs under an entry guard that pairs the ordered escapes at
each declaration call and the grants from the stored value at each volatile
store. This holds for divergence and at each world.
:::

:::readable Koan.Gpu.trace_replaceBody_isRefinedBy_of_from Koan.Gpu.trace_replaceBody_isRefinedBy_of_from_world (fingerprint := "14347678742052819504")
*Replacing a callee.* In the module of any table of a valid module,
compare the two bodies from identical arguments and traced states. Each
other caller has a guard supplying the old body's guarded entries. Its
observed runs refine after replacement, including at each world. Until a
black box can speak of a tail call (#293), the functions of the table's
module hold no $`\mathsf{byval}` or $`\mathsf{sret}` marker
(`Core.copyFree`).
:::
