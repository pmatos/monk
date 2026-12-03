import VersoManual
import Koan.Execution.MemoryModes
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on modes with memory, which renders
`Koan.Execution.MemoryModes` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Modes with memory: readable blocks" =>

:::moduleDocs (fingerprint := "1376257287775258209")
:::

:::readable Koan.Func.memTree (fingerprint := "10814286764969653037")
*Definition: the tree of a run with memory.* Where the units of the memory
$`x` are $`u(x)` bits wide, the tree of a run with memory of the function
$`f` of the module $`M` on $`\vec{v}` with $`k` steps is its run in the
state layer over the
{ref "The-koan-specification--Execution--Choice-trees"}[tree of choices],
by the dialect's semantics there, from the memories $`S_0`, with the
memories dropped at the end of each path:

$$`\mathrm{tree}^{\mathrm{mem}}_{M,f}(S_0, \vec{v}, k) = \mathrm{map}_{(r, S) \mapsto r}(\mathrm{run}_{M,f}(\vec{v}, k)(S_0))`

It sees a return as its values; the modes that see each return at its
end walk the tree that keeps the memories (pmatos/funk#233). From
{ref "The-koan-specification--Memory--The-memories-a-run-starts-with"}[the memories a run starts with], this is the tree
that the {ref "The-koan-specification--Execution--Exhaustive___-scripted-and-sampled-modes"}[modes]
walk.
:::

:::readable Koan.MemMapsDenote Koan.Func.memTree_toSet (pin := Koan.Func.memRuns) (fingerprint := "2396068880084259374")
*Definition: the semantics in the tree denotes the semantics with memory.*
At a naming $`\rho` of the dialect's memories, with layout entries
$`\ell`, its semantics in the layer
over the tree of choices _denotes_ its
{ref "The-koan-specification--Memory--Memory-obligations"}[semantics with memory]
when the set of a tree, translated through the layer, maps each op's
computation in the one to its computation in the other.

*Theorem: the tree of a run with memory has the run with memory as its
set.* When it does, for every module $`M`, function $`f`, arguments
$`\vec{v}` and fuel $`k`, the set of
$`\mathrm{tree}^{\mathrm{mem}}_{M,f}(\mathrm{start}(L), \vec{v}, k)` is the
{ref "The-koan-specification--Memory--Runs-with-memory"}[run with memory]
of $`f` at $`\rho`, on $`\vec{v}` at fuel $`k`. The proof is the
{ref "The-koan-specification--Execution--Monad-morphisms"}[interpreter's morphism theorem]
through the layer, at the memories the run starts with, and the set of a
tree keeps
mapping a function over its results.
:::

:::readable Koan.Func.memExplore_outcomes Koan.Func.memExplore_stuck (pin := Koan.Run.outcomes) (pin := Koan.Run.IsStuck) (pin := Koan.ChoiceTree.Leaf.pathEnd) (fingerprint := "16022131091204410548")
*Theorem: exhaustive mode gives exactly the outcomes of a run with
memory.* When the semantics in the tree denotes the semantics with memory
at $`\rho`, for every module $`M`, function $`f`, arguments $`\vec{v}`,
fuel $`k` and choice budget $`B`, let $`R_k` be the run with memory of
$`f` at $`\rho` on $`\vec{v}` at fuel $`k`. If exhaustive mode on
$`\mathrm{tree}^{\mathrm{mem}}_{M,f}(\mathrm{start}(L), \vec{v}, k)` with budget $`B` gives
the list $`L`, then for every outcome $`o`,

$$`o \in \mathrm{out}(R_k) \iff \exists (\ell, c) \in L.\ \mathrm{path\_end}(\ell) = \mathsf{outcome}~o`

*Theorem: it lists a stuck path exactly when the run has one.* With the
same hypotheses, $`R_k` is stuck exactly when some leaf of $`L` has the
path end $`\mathsf{stuck}~s`, for some $`s`. Both follow from the theorem
above and exhaustive mode's theorem on any tree.
:::

:::readable Koan.Func.memScript_outcomes Koan.Func.memScript_stuck (pin := Koan.Run.outcomes) (pin := Koan.Run.IsStuck) (pin := Koan.ChoiceTree.Leaf.pathEnd) (fingerprint := "15306025203092224833")
*Theorem: on a sequence that fits, scripted mode gives an outcome of a run
with memory.* With the same hypotheses, for every $`\mathrm{read}` and
choice sequence $`\mathit{cs}`, if scripted mode on
$`\mathrm{tree}^{\mathrm{mem}}_{M,f}(\mathrm{start}(L), \vec{v}, k)` following
$`\mathit{cs}`, from no choices made, reaches the leaf $`\ell` with no
misfit, and $`\mathrm{path\_end}(\ell) = \mathsf{outcome}~o`, then
$`o \in \mathrm{out}(R_k)`.

*Theorem: it reports a stuck path only when the run has one.* If
$`\mathrm{path\_end}(\ell) = \mathsf{stuck}~s`, then $`R_k` is stuck.
:::
