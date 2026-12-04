import VersoManual
import Koan.Execution.MemoryFinite
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on ops of finitely many outcomes, which
renders `Koan.Execution.MemoryFinite` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Ops of finitely many outcomes: readable blocks" =>

:::moduleDocs (fingerprint := "16027966607776233957")
:::

:::readable Koan.SetM.FinitelyMany Koan.FinitelyMany Koan.FinitelyMany.lift (fingerprint := "14908260270007337086")
*Definitions and theorem: finitely many outcomes.* A computation $`x` of
the set monad has _finitely many results_ when some list holds every
$`a` with $`\mathrm{ok}(a) \in x`. A computation $`c` of the state layer
has _finitely many outcomes_ when, from each state $`S`, some list holds
every $`(a, S')` with $`\mathrm{ok}(a, S') \in c(S)`. UB is not counted. A
computation of the set monad with finitely many results, lifted into the
state layer, has finitely many outcomes: from $`S` it ends with $`S`.
:::

:::readable Koan.ChoiceTree.toSet_finitelyMany (pin := Koan.ChoiceTree.toSet) (fingerprint := "214376019895278258")
*Theorem: a tree of choices has finitely many results.* The set of the ways
a tree's paths end has finitely many results: a leaf has at most one, and a
choice of $`w` bits has $`2^w` subtrees, each with finitely many.
:::

:::readable Koan.List.exists_cover Koan.List.exists_budget (fingerprint := "12144165027478046457")
*Theorems: finitely many lists, finitely many budgets.* When each member
$`a` of a list has a list that holds every $`b` with $`P(a, b)`, one list
holds every such $`b` of every member: their concatenation. When each
member $`a` has a budget $`m` with $`Q(a, m)`, and $`Q(a, \cdot)` holds of
every larger budget once it holds, one budget serves every member: the
largest.
:::

:::readable Koan.FinitelyManyRets Koan.FinitelyManyRets.mapVal (fingerprint := "14224120354663450210")
*Definition and theorem: a run that returns finitely many things.* A run
_returns finitely many things_ when some list holds every $`b` it may
return. Mapping its returns keeps that.
:::

:::readable Koan.OpsFinite (fingerprint := "18105792672774389104")
*Definition: ops of finitely many outcomes.* The ops of a dialect have
finitely many outcomes, in a semantics in the state layer over the
memories, when each op that runs by its own rule, a terminator or an op
with no callee, on each operands, has finitely many outcomes: its results
with the memories, as an op that is not a terminator, and where control
goes with the memories, as a terminator; and the rule of each op whose
callee is picked has finitely many outcomes, on each operands and whatever
the run says it can call. It is how the assumption of
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[observable behaviour],
that every choice has finitely many options, reads with memory.
:::

:::readable Koan.Func.MemCallsAt.cover (pin := Koan.Func.MemCallsAt) (fingerprint := "12923359616412877295")
*Theorem: finitely many calls.* When the ops of the dialect have finitely
many outcomes, an op, on its operands, from given memories, calls finitely
many symbols on finitely many arguments, with finitely many differences
between the steps its op leaves and the steps its call leaves, from finitely
many memories: one callee when it names it, and one for each outcome of its
rule to pick one otherwise.
:::

:::readable Koan.Func.memCall_exhausted_iff Koan.Func.memCall_ub_of_memOps Koan.Func.memOps_notExhausted_up Koan.Func.memCall_notExhausted_up (pin := Koan.Func.memCall) (fingerprint := "15607928927184811278")
*Theorems: running out of fuel at a budget.* A callee in its frame from
$`S` runs out of fuel exactly when its ops do from $`\mathrm{enter}(S)`,
and UB of its ops is UB of the callee in its frame. A run of ops, or of a
callee in its frame, that does not run out of fuel at a budget $`m` does
not at any budget $`m' \ge m`: a path that runs out of fuel at $`m'` runs
out of fuel at $`m`.
:::

:::readable Koan.Func.memOps_finitelyManyRets Koan.Func.CallRunsOut Koan.Func.CallRunsOut.down Koan.Func.memCall_finitelyManyRets (pin := Koan.Func.memOps) (fingerprint := "7253110468897648229")
*Theorems: a run at one budget returns finitely many things.* When the ops
of the dialect have finitely many outcomes, the run of ops
$`\mathrm{ops}_M(n, f, E, o^*) \mathbin{@} S` returns finitely many things,
for every function, environment, ops and memories, and so does a callee in
its frame. The proof is by strong induction on $`n`, following
{ref "The-koan-specification--Memory--The-ways-a-step-with-memory-goes-on"}[the ways a step goes on]:
an op that runs by its own rule goes on in finitely many ways, each into a
rest with fewer steps; a callee returns finitely many things at $`n`, each
followed by a rest with at most $`n` steps.
A path of a call that runs out of fuel does so in its callee, or in the
rest of the caller's ops after the callee returns; with fewer steps it
runs out of fuel too.
:::
