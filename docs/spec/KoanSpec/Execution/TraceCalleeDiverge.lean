import VersoManual
import Koan.Execution.TraceCalleeDiverge
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on divergence across black boxes, which renders
`Koan.Execution.TraceCalleeDiverge` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Divergence across black boxes: readable blocks" =>

:::moduleDocs (fingerprint := "1650986867280686603")
:::

:::readable Koan.Stream.eq_cat Koan.TBranch.acts_isRefinedBy (fingerprint := "2197451152759956483")
*Theorems.* A stream whose first acts are those of $`l` is $`l`, then the
stream after $`|l|` places. When each move of one branch shows acts refined
by the other's move, the streams of the two branches refine each other.
:::

:::readable Koan.TCfg.Follows.allows Koan.TCfg.Follows.allows_of_good (fingerprint := "3630015897064267567")
*Theorem: divergence across black boxes.* Let every path of every op and
of every external call show
exactly one step, every op that runs by its own rule, and every external call,
have finitely many
outcomes, given the world's answers, the target $`M'` run each call as the
source $`M` does, and the ops of $`M`'s functions that run by their own rule
be monotone. Let the starting pair belong to a guard closed under matching
steps, operation-input agreement, external agreement and the black-box entry condition.
Let what a call does at the places of a signature show nothing, have
finitely many outcomes and be monotone, and do the default at the places of the
function that runs and of both modules' functions where a tail call
reaches a black box (#293). A target configuration that shows a closed stream $`T` at every
budget, or only at unboundedly many budgets, is allowed, with $`T`, by
every source configuration that follows it.

The target has a branch of moves that shows all of $`T` (the target's
branch). Suppose the source did not allow $`T`. Then at each move of the
target the source follows with a move of its own, whose acts the target's
refine. Each new pair stays in the same guard and does not allow the stream after it either. By dependent choice
the source has a branch of its own, which shows at every budget a stream
refined by $`T`. So the source allows $`T` after all.
:::
