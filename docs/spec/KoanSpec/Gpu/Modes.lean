import VersoManual
import Koan.Gpu.Modes
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the modes of the core and `gpu`,
which renders `Koan.Gpu.Modes` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Modes of the core and gpu: readable blocks" =>

:::moduleDocs (fingerprint := "10572757047142791961")
:::

:::readable Koan.Gpu.memName (fingerprint := "13825472078770372078")
*Definition: the run's names for the sum's memories.* `gpu` has no memory
of its own, so each memory of the sum is a core memory, and the run names
it by its number, as the core's modes do. Work-group memory is the memory
of the host's layout that an allocation's result names.
:::

:::readable Koan.Gpu.treeDenote Koan.Gpu.memTreeDenote Koan.Gpu.memTreeHooks (fingerprint := "16928479949688037655")
*Definition: the sum's rules in the tree of choices.* In the state layer
over the tree of choices, a question of `gpu` gives its results and keeps
the memories, and an allocation allocates for the whole run by its rule
with memory. A core op runs by the core's rules with memory in the tree, where
the run names each core memory as the sum does and gives each op the items
it gives the sum's ops; an op with no rule ends its path with no outcome,
naming that op.

The sum's rules in the tree do the default at the places of a signature: no
slot, and each argument and result as it is.
:::

:::readable Koan.Gpu.treeMapsDenote Koan.Gpu.ordinary_memMapsDenote (fingerprint := "69311561868583044")
The tree and set semantics agree on GPU extension instructions and on ordinary core memory instructions. The exhaustive, scripted and sampled mode comparisons therefore apply to the selected entry and reachable callees when they contain no assembly.
:::

:::readable Koan.Gpu.modeTree Koan.Gpu.Leaf Koan.Gpu.exhaustive Koan.Gpu.scripted Koan.Gpu.sampled (pin := Koan.ChoiceTree.explore) (pin := Koan.ChoiceTree.script) (pin := Koan.ChoiceTree.sample) (pin := Koan.Func.memTree) (fingerprint := "16494182526565632471")
*Definition: the modes on a function of the sum.* At a work-item, for a
function $`f` of a module $`M` of the sum, arguments $`\vec{v}` and fuel
$`k`, the tree of $`f`'s run is its run with memory in the tree of choices,
from the memories that hold the globals of $`M`'s own table, where each
memory has its entry in $`M`'s data layout, the run names the sum's
memories by their numbers, and it gives each op the items of $`M`'s own
table. A leaf of the
tree is how a path ends. Exhaustive, scripted and sampled mode walk the
tree as they walk the core's. `koan-ref run` computes these three, and the
walk that tries a few NaNs below, on a function of the module or a kernel
of a nested module run in the module of its table, and nothing else.
:::

:::readable Koan.Gpu.exhaustive_memOutcomes Koan.Gpu.exhaustive_memStuck (pin := Koan.Run.outcomes) (pin := Koan.Run.IsStuck) (pin := Koan.ChoiceTree.Leaf.pathEnd) (fingerprint := "3853856389753292009")
*Theorems: exhaustive mode gives exactly the outcomes.* At every
work-item, within its choice budget, exhaustive mode on a function of the
sum lists exactly the outcomes of its run with memory at the fuel it runs
with, where the run gives each op the items of the module's own table, and
lists a stuck path exactly when the run has one.

The theorem asks that $`f` reach no inline assembly, so that the run
with memory is that of the interpreter restricted to ordinary
instructions.
:::

:::readable Koan.Gpu.exhaustiveNaN (pin := Koan.ChoiceTree.exploreNaN) (fingerprint := "5638365093861060545")
*Definition: the walk that tries a few NaNs on a function of the sum.* At a
work-item, with the numbers $`\vec{n}`, it walks the tree of the run as
the {ref "The-koan-specification--Memory--Exhaustive-runs-that-try-a-few-NaNs"}[walk that tries a few NaNs]
does. `koan-ref run --exhaustive --nans` computes it (ADR-2026-11-16-0855).
:::

:::readable Koan.Gpu.exhaustiveNaN_memOutcomes Koan.Gpu.exhaustiveNaN_memStuck Koan.Gpu.exhaustiveNaN_exact (pin := Koan.Run.outcomes) (pin := Koan.Run.IsStuck) (pin := Koan.ChoiceTree.Leaf.pathEnd) (fingerprint := "11673379105305193571")
*Theorems: the walk that tries a few NaNs gives outcomes, and all of them
without a NaN choice.* At every work-item, each outcome that it lists on a
function of the sum, and each stuck path, is one of its run with memory at
the fuel it runs with. When no path that it lists made a NaN choice, it
lists exactly the outcomes of the run.

The theorem asks that $`f` reach no inline assembly, so that the run
with memory is that of the interpreter restricted to ordinary
instructions.
:::

:::readable Koan.Gpu.scripted_memOutcomes Koan.Gpu.scripted_memStuck (pin := Koan.Run.outcomes) (pin := Koan.Run.IsStuck) (pin := Koan.ChoiceTree.Leaf.pathEnd) (fingerprint := "245155009302748978")
*Theorems: scripted mode gives an outcome.* At every work-item, on a choice
sequence that fits, scripted mode on a function of the sum gives an outcome
of its run with memory, and reports a stuck path only when the run has one.

The theorem asks that $`f` reach no inline assembly, so that the run
with memory is that of the interpreter restricted to ordinary
instructions.
:::

:::readable Koan.Gpu.sampled_fits Koan.Gpu.sampled_memOutcomes Koan.Gpu.sampled_memStuck (pin := Koan.ChoiceTree.readChosen) (pin := Koan.Run.outcomes) (pin := Koan.Run.IsStuck) (pin := Koan.ChoiceTree.Leaf.pathEnd) (fingerprint := "10178514106149496558")
*Theorems: sampled mode gives an outcome.* The values that sampled mode
chose are a choice sequence that fits the run: scripted mode on them reports
the same path, with as many choices. So, whatever the generator, sampled
mode gives an outcome of the run with memory, and reports a stuck path only
when the run has one.

The theorem asks that $`f` reach no inline assembly, so that the run
with memory is that of the interpreter restricted to ordinary
instructions.
:::
