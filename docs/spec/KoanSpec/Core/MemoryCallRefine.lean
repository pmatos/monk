import VersoManual
import Koan.Core.MemoryCallRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on congruence in a core callee, which
renders `Koan.Core.MemoryCallRefine`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Congruence in a core callee: readable blocks" =>

:::moduleDocs (fingerprint := "3220663250365306671")
:::




:::readable Koan.Core.replaceBody_isRefinedBy_of_from Koan.Core.caller_isRefinedBy_of_from (fingerprint := "10142751050005460037")
*Theorem: congruence in a core callee, from given memories.* Let $`M` be a
valid core module, $`g` a function of $`M` with the symbol $`s`, $`b` a
region, and $`M[s \leftarrow b]` the module with $`b` in place of $`g`'s
body. Take a layout and naming of the core's memories. If
$`g[s \leftarrow b]` in $`M[s \leftarrow b]`, run from any memories,
refines $`g` in $`M`, the memories it ends with included, then for every
function $`f` of $`M`, the runs with memory of $`f[s \leftarrow b]` in
$`M[s \leftarrow b]` refine those of $`f` in $`M`, calls and recursion
included. No budget is asked, whatever the parameter types of $`g`,
pointers included, and whatever $`b` does to the memories: every core op
has finitely many outcomes, so
{ref "The-koan-specification--Memory--Congruence-in-the-callee-with-ops-of-finitely-many-outcomes"}[congruence with ops of finitely many outcomes]
applies (pmatos/funk#214). So every function of $`M` whose symbol is not $`s`, a caller
of $`g` or not, is refined with memory by itself in $`M[s \leftarrow b]`.

The theorem asks that $`f`, $`g` and their replacements reach no
inline assembly (`AssemblyFreeReplacement`). Until a black box can speak
of a tail call (#293), it also asks that no function of the module hold a
$`\mathsf{byval}` or $`\mathsf{sret}` marker (`Core.copyFree`): a chain of
tail calls that reaches a black box gives its results at the places of the
function whose call began it.
:::

:::readable Koan.Core.replaceBody_isRefinedBy Koan.Core.caller_isRefinedBy (fingerprint := "1055864200135610418")
*Theorems: congruence in a core callee that touches no memory, with
memory.* With $`M`, $`g`, $`s` and $`b` as above, let $`s` reach no memory
both in $`M` and in $`M[s \leftarrow b]`. If the runs with
memory of $`g[s \leftarrow b]` in $`M[s \leftarrow b]` refine those of $`g`
in $`M`, then for every function $`f` of $`M`, the runs with memory of
$`f[s \leftarrow b]` in $`M[s \leftarrow b]` refine those of $`f` in $`M`,
calls and recursion included, at every layout and naming of the core's
memories:

$$`\mathrm{runs}^{\mathrm{mem}}_{M,g} \sqsubseteq \mathrm{runs}^{\mathrm{mem}}_{M[s \leftarrow b],g[s \leftarrow b]} \implies \forall f \in M.\ \mathrm{runs}^{\mathrm{mem}}_{M,f} \sqsubseteq \mathrm{runs}^{\mathrm{mem}}_{M[s \leftarrow b],f[s \leftarrow b]}`

So every function of $`M` whose symbol is not $`s`, a caller of $`g` or
not, is refined with memory by itself in $`M[s \leftarrow b]`: the case an
optimizer meets when it rewrites one function. Nothing is asked of the
parameter types of $`g`, pointers included. Since $`g` reaches no memory
in either module, its
{ref "The-koan-specification--Memory--Congruence-in-a-callee-that-touches-no-memory"}[runs from given memories are its runs with memory],
so the hypothesis gives refinement from given memories and the theorem
above applies (pmatos/funk#214). Until pmatos/funk#214 this form asked that $`g` have no pointer
parameter, as the human ruled on pmatos/funk#373 (2026-11-13). A core function
reaches no memory when no function in its reach has an
$`\mathsf{alloca}`, a load, a store, a copy, a move or a fill, the core
ops that touch memory. Its hypothesis is refinement with memory, from the
memories a run starts with, which says nothing of a callee that
touches memory; such a callee uses the theorem from given memories above.

Congruence goes through the lawful class, so it asks for a valid module, as
the form over the runs in the set monad did. The comparison is between real behaviours when the new function is valid
in the old module's context: then the new module is valid, and neither
module's runs have a stuck path. A body that is stuck at once meets the
hypothesis with an empty behaviour, which refines every source.

The theorem asks that $`f`, $`g` and their replacements reach no
inline assembly (`AssemblyFreeReplacement`). Until a black box can speak
of a tail call (#293), it also asks that no function of the module hold a
$`\mathsf{byval}` or $`\mathsf{sret}` marker (`Core.copyFree`): a chain of
tail calls that reaches a black box gives its results at the places of the
function whose call began it.
:::

:::readable Koan.Core.args_isRefinedBy  (fingerprint := "13803062990073533506")
When the selected entry and its possible callees are assembly-free, refining its arguments refines its observed runs at every memory naming and layout. Assembly in another disconnected function leaves this guarantee applicable.
:::

:::readable Koan.Core.AssemblyFreeReplacement Koan.Core.quiet_memRuns Koan.Core.quiet_memRunsFrom (fingerprint := "5536900650672727257")
The original caller and callee and their replacements each execute only ordinary instructions. Both from the initial memory and from supplied memories, restricting the interpreter to ordinary instructions then preserves the complete set of runs.
:::
