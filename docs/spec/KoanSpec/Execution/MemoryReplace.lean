import VersoManual
import Koan.Execution.MemoryReplace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on replacing a callee, with memory,
which renders `Koan.Execution.MemoryReplace` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "Replacing a callee, with memory: readable blocks" =>

:::moduleDocs (fingerprint := "9071498805824407171")
:::

:::readable Koan.Module.replaceBody_memCallsRefined (pin := Koan.MemBlackBox) (pin := Koan.MemCallsRefined) (fingerprint := "5781100399217574263")
*Theorem: the module with a new body runs each call as the module does.*
In a module $`M` whose symbols are unique, let every op of its functions
that runs by its own rule be monotone with memory, and the refinement of
values be transitive. Let $`g'` and $`M'` be $`g` and $`M` with the body of
$`g` replaced. If $`g'` in $`M'` refines $`g` in $`M` from given memories,
then $`M'` runs each call with memory as $`M` does: every symbol other than
$`g`'s names the same function in both, the two modules can call the same
symbols, and $`g` and $`g'` are a black box,
whose refinement is refined arguments and memories for $`g` in $`M`, then
the hypothesis.
:::

:::readable Koan.Func.memRunsFrom_replaceBody_isRefinedBy (pin := Koan.FuncRuns.IsRefinedBy) (pin := Koan.FuncRuns.BoundedBy) (pin := Koan.Func.MemOpsMonotone) (pin := Koan.MemCallsBounded) (fingerprint := "6123339939274827835")
*Theorem: congruence in the callee, with memory.* In a module $`M` whose
symbols are unique, let every op of its functions that runs by its own rule
be monotone with memory, and the refinement of values be reflexive and
transitive. Let $`g` be a function of $`M`, and $`g'` and $`M'` be $`g`
and $`M` with the body of $`g` replaced
({ref "The-koan-specification--Execution--Replacing-a-body"}[replacing a body]).
If, on each argument vector and from each memories, the behaviour of $`g'`
in $`M'` refines that of $`g` in $`M`, values and memories, and the runs
of $`g'` from given memories are bounded by one budget $`B`, so that past
it no run of $`g'` from any memories runs out of fuel unless it diverges,
then every function of $`M` is refined so by its
counterpart in $`M'`:

$$`\mathrm{runs}^S_{M,g} \sqsubseteq \mathrm{runs}^S_{M',g'} \implies \forall f \in M.\ \mathrm{runs}^S_{M,f} \sqsubseteq \mathrm{runs}^S_{M',f'}`

Each call of $`g` is a black box with memory, by the theorem above, whose
calls are bounded by $`B`. Runs in the set monad get $`B` from finitely many
argument vectors; the memories a call starts from are infinitely many, so
here $`B` is a hypothesis. When every op of the dialect has finitely many
outcomes, no budget is needed:
{ref "The-koan-specification--Memory--Congruence-in-the-callee-with-ops-of-finitely-many-outcomes"}[congruence with ops of finitely many outcomes],
as for the core. This theorem asks no finitely many outcomes, so it stays
for a dialect whose ops may have infinitely many.

It also asks that what a call does at the places of a signature be
monotone with memory, and do the
{ref "The-koan-specification--Execution--The-defaults-at-the-places-of-one-function"}[default]
at the places of $`M`'s functions: a tail call may reach $`g`, a black box
that speaks only of whole calls, until #293 lets it speak of a tail call.
:::

:::readable Koan.Func.Valid.memOpsMonotone (fingerprint := "2963827421956571503")
*Theorem: a valid function's ops are monotone with memory.* When every
valid op instance that calls no function is monotone
in a semantics in the state layer, and every valid op instance whose callee
is picked has a monotone rule to pick it there, so does every such op of a
valid function, since each of its ops is a valid op instance.
:::

:::readable Koan.Func.memRunsFrom_args_isRefinedBy_of_lawful Koan.Func.memRuns_args_isRefinedBy_of_lawful (pin := Koan.LawfulDialectMonotone) (fingerprint := "7375447341533022345")
*Theorems: refined arguments, with memory, by the class alone.* For a
dialect lawful in its monotonicity, in a module whose functions are all
valid, at every naming of the dialect's memories: the behaviour of a
function on arguments $`\vec{v}'` from memories $`S'` refines its
behaviour on $`\vec{v} \sqsubseteq \vec{v}'` from $`S \sqsubseteq S'`,
values and memories; and its behaviour with memory on $`\vec{v}'` refines
its behaviour with memory on $`\vec{v}`, calls and recursion included,
whatever its ops do to the memories.
:::

:::readable Koan.Func.memRuns_replaceBody_isRefinedBy_of_bound (fingerprint := "315977355642630831")
*Theorem: congruence in the callee, with memory, for a lawful dialect.*
For a dialect lawful in its monotonicity, in a valid module, at every
naming of the dialect's memories, the class gives that every op is
monotone with memory. The rest is asked as above: that refinement of
values be reflexive and transitive, that $`g'` refine $`g` from given
memories, that its runs from given memories be bounded by one budget, and
that the places be monotone with memory and do the default at the places
of the module's functions.
Then replacing the body of $`g` refines every function of the module from
given memories, and so with memory, calls and recursion included, whatever
the new body.
:::
