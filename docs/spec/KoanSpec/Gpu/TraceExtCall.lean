import VersoManual
import Koan.Gpu.TraceExtCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "External calls of the core and GPU" =>

:::moduleDocs (fingerprint := "4725628915303514022")
:::

:::readable Koan.Gpu.gpu_instDialectTrace Koan.Gpu.gpu_liftsMem Koan.Gpu.coreGpu_instDialectTrace Koan.Gpu.gpu_traceHooksDefault (fingerprint := "6261105842348063354")
*Semantics.* GPU ops lift the memory semantics at each work-item. The sum
uses each side's traced rules. Its external calls show the core's events.

A call of `gpu` does the default at the places of a signature in the traced
layer.
:::

:::readable Koan.Gpu.coreTy Koan.Gpu.coreVal Koan.Gpu.ExternalCall.coreTypes Koan.Gpu.ExternalCall.coreValues Koan.Gpu.extCall_iff (fingerprint := "779222034066210345")
*A declaration call.* GPU adds no types. Projecting the arguments and
result types to the core gives exactly the possible results of the call.
The sum embeds the returned values and the single core act, preserving the
reply, actions and final state.
:::

:::readable Koan.Gpu.extCall_types Koan.Gpu.extCall_exists Koan.Gpu.extCall_progress (fingerprint := "10471962351063185496")
*Theorems.* Every reply accepted by the sum yields exactly the requested result types. At every state the world can give such a reply, choosing poison at each result type and taking no memory actions.
:::

:::readable Koan.Gpu.ExternalCall.coreVal_refines Koan.Gpu.ExternalCall.toSum_refines Koan.Gpu.ExternalCall.map_refines Koan.Gpu.ExternalCall.corePtrs Koan.Gpu.extCall_monotone Koan.Gpu.extCall_finite (fingerprint := "3568754534339291038")
*Refinement and finiteness.* The projected arguments hold the same
pointers. Projection and embedding preserve refinement of each value,
and mapping them preserves pointwise list refinement. When the two calls leave equal ordered escapes, the sum inherits
the core's matching path. For fixed answers, the sum embeds only finitely
many results.
:::
