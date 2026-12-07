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

:::moduleDocs (fingerprint := "6819145561016063382")
:::

:::readable Koan.SetM.FinitelyMany Koan.FinitelyMany Koan.FinitelyMany.lift Koan.FinitelyMany.pure (fingerprint := "8817302632743803967")
*Definitions and theorem: finitely many outcomes.* A computation $`x` of
the set monad has _finitely many results_ when some list holds every
$`a` with $`\mathrm{ok}(a) \in x`. A computation $`c` of the state layer
has _finitely many outcomes_ when, from each state $`S`, some list holds
every $`(a, S')` with $`\mathrm{ok}(a, S') \in c(S)`. UB is not counted. A
computation of the set monad with finitely many results, lifted into the
state layer, has finitely many outcomes: from $`S` it ends with $`S`. A
computation that returns at once has one outcome.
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

:::readable Koan.HooksFinite Koan.HooksFinite.of_default Koan.OpsFinite (fingerprint := "14843255901654051738")
*Definitions: ops and places of finitely many outcomes.* A dialect's
places have finitely many outcomes in the state layer when
$`\mathrm{resultSlot}`, $`\mathrm{enterArg}` and $`\mathrm{leaveResult}`
each have finitely many outcomes on every input
({ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[the places of a signature]).
The defaults do: each returns at once.

The ops of a dialect have
finitely many outcomes, in a semantics in the state layer over the
memories, when each op that runs by its own rule, a terminator or an op
with no callee, on each operands, has finitely many outcomes: its results
with the memories, as an op that is not a terminator, and where control
goes with the memories, as a terminator; and the rule of each op whose
callee is picked has finitely many outcomes, on each operands and whatever
the run says it can call; and its places have finitely many outcomes. It
is how the assumption of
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

:::readable Koan.Func.memOps_notExhausted_up Koan.Func.memCall_notExhausted_up Koan.Func.MemTailsAt.cover (pin := Koan.Func.memCall) (fingerprint := "6552061599031932122")
*Theorems: running out of fuel at a budget.* A run of ops, or of a call
once its callee is entered, that does not run out of fuel at a budget $`m` does
not at any budget $`m' \ge m`: a path that runs out of fuel at $`m'` runs
out of fuel at $`m`.
A proper tail call, on its operands, from given memories, calls finitely
many symbols on finitely many arguments from finitely many memories, when
the rule of each op whose callee is picked has finitely many outcomes.
:::

:::readable Koan.Func.CallRunsOut Koan.Func.CallRunsOut.down (pin := Koan.Func.memOps) (fingerprint := "7021557518861284084")
*Definition and theorem: a call that runs out of fuel.* A path of a call
that runs out of fuel does so in its callee, or in the rest of the
caller's ops after the callee returns; with fewer steps it runs out of
fuel too.
:::
