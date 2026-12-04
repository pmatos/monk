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

:::moduleDocs (fingerprint := "11032237679504696765")
:::

:::readable Koan.Gpu.coreGpu_instInhabitedAnswer Koan.Gpu.event_isRefinedBy_refl Koan.Gpu.event_isRefinedBy_trans (fingerprint := "6148549746686832779")
*Events at a work-item.* The sum inherits a default answer. Its events
refine themselves, and successive refinements compose.
:::

:::readable Koan.Gpu.opLiftsMem Koan.Gpu.traceOpsMonotone Koan.Gpu.opsTraceFinite (fingerprint := "10583426476434232645")
*Theorems.* Each ordinary op lifts the memory rule on its side of the
dialect sum. Calls to declarations inherit the core's monotonicity on
equal ordered escapes and its finite branching at fixed world answers.
:::

:::readable Koan.Gpu.trace_args_isRefinedBy Koan.Gpu.trace_args_isRefinedBy_world (fingerprint := "15915244582320728901")
*Refined arguments.* At each work-item, refining arguments give refining
observable runs under an entry guard that pairs the ordered escapes at
each declaration call. This holds for divergence and at each world.
:::

:::readable Koan.Gpu.trace_replaceBody_isRefinedBy_of_from Koan.Gpu.trace_replaceBody_isRefinedBy_of_from_world (fingerprint := "3057619918091102177")
*Replacing a callee.* In the module of any table of a valid module,
compare the two bodies from identical arguments and traced states. Each
other caller has a guard supplying the old body's guarded entries. Its
observed runs refine after replacement, including at each world.
:::
