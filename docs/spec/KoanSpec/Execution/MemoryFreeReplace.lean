import VersoManual
import Koan.Execution.MemoryFreeReplace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on congruence in a callee that touches no
memory, which renders `Koan.Execution.MemoryFreeReplace`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Congruence in a callee that touches no memory: readable blocks" =>

:::moduleDocs (fingerprint := "16660441544490214397")
:::

:::readable Koan.Func.memRunsFrom_ret_iff Koan.Func.memRunsFrom_ub_iff Koan.Func.memRunsFrom_exhausted_iff_memRuns (pin := Koan.Func.memRuns) (fingerprint := "13449767310913626759")
*Theorems: runs from given memories are runs with memory.* Let the ops of
the dialect ignore the memories where they touch none, at a layout and
naming of its memories, and let $`f` reach no memory. Then
at every budget and from every memories $`S`, the run of $`f` from $`S`
returns $`(\vec{w}, S')` exactly when $`S' = S` and its
{ref "The-koan-specification--Memory--Runs-with-memory"}[run with memory]
returns $`\vec{w}`, and hits UB, or runs out of fuel, exactly when its run
with memory does.
:::

:::readable Koan.Func.memRunsFrom_isRefinedBy_of_memRuns (fingerprint := "3605022350616764625")
*Theorem: refinement with memory is refinement from given memories, for
functions that touch no memory.* When $`f` in $`M` and $`f` with a new
body in $`M'` both reach no memory, and the second refines
the first with memory, it refines it from given memories too, the memories
they end with included: from $`S`, both end with $`S`, which refines
itself.
:::

:::readable Koan.Func.memRuns_replaceBody_isRefinedBy_of_finite Koan.Func.memRuns_replaceBody_isRefinedBy_of_memRuns (pin := Koan.LawfulDialectMonotone) (fingerprint := "18153202433447129256")
*Theorems: congruence in the callee, with no budget, for a callee that
touches no memory.* For a dialect lawful in its monotonicity, whose values'
refinement is reflexive and transitive, whose places are monotone with
memory and do the default at the places of the module's functions, at a
layout and naming at which its ops ignore the memories where they touch
none: let $`M` be a valid module,
$`g` a function of $`M` whose parameter types have finitely many argument
vectors, $`b` a new body, and $`M'` the module with $`g`'s body replaced by
$`b`, in which $`g` reaches no memory. If $`g` in $`M'`
refines $`g` in $`M` from given memories, then every function of $`M` is
refined by its counterpart in $`M'`, from given memories and with memory,
calls and recursion included. If $`g` reaches no memory in $`M`
too, it is enough that $`g` in $`M'` refine $`g` in $`M` with
memory.

It is the
{ref "The-koan-specification--Memory--Replacing-a-callee___-with-memory"}[theorem on replacing a callee with memory],
whose budget comes from the finitely many argument vectors, as for runs in
the set monad. The human ruled on pmatos/funk#373 on 2026-11-13 that the core's
congruence take this form for a callee that touches no memory, and ask for
the budget only of a callee that touches memory, until pmatos/funk#214 removed the
budget. Since pmatos/funk#214, no budget is needed when every op has finitely many
outcomes:
{ref "The-koan-specification--Memory--Congruence-in-the-callee-with-ops-of-finitely-many-outcomes"}[congruence with ops of finitely many outcomes],
which the core uses in both its forms, with no finitely many argument
vectors. These theorems ask no finitely many
outcomes, so they stay for a dialect whose ops may have infinitely many.
:::

:::readable Koan.Func.memRuns_replaceBody_isRefinedBy_of_opsFinite_memRuns (pin := Koan.OpsFinite) (fingerprint := "9807352183166280406")
*Theorem: congruence in the callee, with memory, for a callee that touches
no memory, with ops of finitely many outcomes.* For a dialect lawful in its
monotonicity, whose values' refinement is reflexive and transitive and
whose places are monotone with memory and do the default at the places of
the module's functions, at a layout and naming at which its ops ignore the
memories where they touch none and each op that runs by its own rule has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many outcomes]:
let $`M` be a valid module, $`g` a function of $`M`, $`b` a new body, and
$`M'` the module with $`g`'s body replaced by $`b`, and let $`g` reach no
memory in $`M` and in $`M'`. If $`g` in $`M'` refines $`g` in $`M` with
memory, then every function of $`M` is refined with memory by its
counterpart in $`M'`, calls and recursion included. Nothing is asked of the
parameter types of $`g`, pointers included.

For functions that touch no memory, refinement with memory is refinement
from given memories (above), so the hypothesis gives refinement from given
memories, and
{ref "The-koan-specification--Memory--Congruence-in-the-callee-with-ops-of-finitely-many-outcomes"}[congruence with ops of finitely many outcomes]
applies. The core's congruence with memory is this theorem for the core
dialect (pmatos/funk#214).
:::
