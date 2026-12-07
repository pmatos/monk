import VersoManual
import Koan.Gpu.AsmCallbackRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Callback runs with assembly in core and GPU modules" =>

:::moduleDocs (fingerprint := "9806083680817792460")
:::

:::readable Koan.Gpu.AsmCallback.Phases Koan.Gpu.AsmCallback.surface Koan.Gpu.AsmCallback.surface_monotone Koan.Gpu.AsmCallback.answer_injective (fingerprint := "12513714170466894906")
The phases of these callback traces have the acts of assembly runs, whose answers either return or report a fault. A call to a declaration shows the core's call event, and the world's final answer returns the core values and the world's actions. Refined arguments and seen units give a refined call event, and two final answers that are equal come from the same payload.
:::

:::readable Koan.Gpu.AsmCallback.opsAt Koan.Gpu.AsmCallback.callAct_inl Koan.Gpu.AsmCallback.assembly_of_volatile (fingerprint := "2819160629226780563")
The combined rule at a keyed oracle runs an assembly block by the traced assembly rule at that oracle. Every op that is not an assembly block runs by the sum's traced rule, and each of its acts returns its answer. The exit and callee choice of every op, an assembly block included, and what a call does at each place of a signature also run by the sum's traced rule with their answers returned. A core act of the sum returns its answer, and a volatile access is never an assembly block.
:::

:::readable Koan.Gpu.AsmCallback.opsAt_assembly Koan.Gpu.AsmCallback.opsAt_traced Koan.Gpu.AsmCallback.opsAt_volatile_traced Koan.Gpu.AsmCallback.opsAt_volatile (fingerprint := "4584082079496736427")
An assembly block runs by the traced assembly rule at the oracle. Any other op runs exactly as the sum's traced rule runs it, each act's answer returned, and so does a volatile access. Unfolded, a volatile access runs the core's volatile step on its operands: it checks the address and asks the world, and its results become values of the sum.
:::

:::readable Koan.Gpu.AsmCallback.opsAt_ordinary Koan.Gpu.AsmCallback.opsAt_exit Koan.Gpu.AsmCallback.opsAt_pick Koan.Gpu.AsmCallback.opsAt_exit_traced Koan.Gpu.AsmCallback.opsAt_pick_traced (fingerprint := "4502853900641037443")
An op that is neither an assembly block nor a volatile access runs by its ordinary memory rule, lifted onto the memories of the traced state, and so do every op's exit and callee choice. The exit and callee choice are also, by definition, the sum's traced rule with each answer returned.
:::

:::readable Koan.Gpu.AsmCallback.assemblyPhase Koan.Gpu.AsmCallback.tracedOps_assembly Koan.Gpu.AsmCallback.observedRuns (fingerprint := "14957286240023734793")
Among the ops of the callback runs, an assembly block runs by the traced assembly rule at the oracle, and each of its acts becomes an ordinary phase. The observed callback runs of a core and GPU function with assembly are the callback runs over the combined rule, with the same oracle at every callback depth and the world's calls and answers as above. At an external call or a callback the world's handles name memories through the names the caller gives. Assembly and volatile accesses name them through the run's own naming of the core's memories, so a caller picks the two namings to agree.
:::
