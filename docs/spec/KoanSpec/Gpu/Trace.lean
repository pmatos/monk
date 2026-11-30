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

:::moduleDocs (fingerprint := "8299664637055009670")
:::

:::readable Koan.Gpu.gpu_instDialectTrace Koan.Gpu.gpu_liftsMem Koan.Gpu.coreGpu_instDialectTrace Koan.Gpu.coreGpu_liftsMem Koan.Gpu.coreGpu_instInhabitedAnswer Koan.Gpu.event_isRefinedBy_refl Koan.Gpu.event_isRefinedBy_trans (fingerprint := "3318388567991151973")
*Definition: the sum's traced semantics.* `gpu` shows no event, so its
traced semantics over the core is its semantics with memory, lifted onto
the memories of the traced state. At every work-item the traced semantics
of the sum is the sum of the core's and `gpu`'s: it shows the core's
events, the external calls, with the core's default answer, and each op
runs by its side's rule, which lifts its rule with memory, so the sum's
traced semantics lifts its semantics with memory. Refinement of its events
is reflexive and transitive.
:::

:::readable Koan.Gpu.trace_args_isRefinedBy Koan.Gpu.trace_args_isRefinedBy_world (fingerprint := "1455322220020417909")
*Theorems: refined arguments over the sum's traced runs.* For every
function of every module of the sum, a module of a nested table included,
wherever a run names the sum's memories, the spec's traced runs on
arguments that refine others refine its traced runs on those others, calls
and recursion included, divergence too, and so at every world. The traced
layer's own theorem for a dialect that shows events proves it, with no
hypothesis.
:::

:::readable Koan.Gpu.trace_replaceBody_isRefinedBy_of_from Koan.Gpu.trace_replaceBody_isRefinedBy_of_from_world (fingerprint := "2612199933208121710")
*Theorems: congruence in a callee of the sum over traced runs.* For each
table $`t` of a valid module $`M`, if $`@g` of $`t` with the new body $`b`,
run in $`M.\mathrm{nest}(t)[g := b]` from given memories, refines $`@g` in
$`M.\mathrm{nest}(t)`, every function of $`t` is refined over the spec's
traced runs by itself with $`@g`'s new body, with no budget: every op of the
sum has finitely many outcomes. The traced layer's own theorem for a dialect
that shows events proves it, the hypothesis from given memories taken to
the traced one by the lift. So it is at every world.
:::

:::readable Koan.Gpu.opLiftsMem Koan.Gpu.traceOpsMonotone Koan.Gpu.opsTraceFinite (fingerprint := "12792322562451148663")
*Theorem: each op of the sum lifts its rule.* Each core op lifts its rule
with memory in the core, and each op of `gpu` in `gpu`, so each op of the
sum does in the sum.

*Theorem: the sum meets the traced obligation.* Every function of the sum
has its ops that run by their own rule monotone in the sum's traced
semantics, wherever a run names the sum's memories: each lifts its rule
with memory and is monotone with memory, and the lift onto the traced
state keeps it; and so is its external-call rule, the lift of its rule with
memory, UB.

*Theorem: the sum meets the hypothesis of divergence.* Every op of the sum
that runs by its own rule, and every external call, has finitely many
outcomes in its traced semantics, given the world's answers.
:::
