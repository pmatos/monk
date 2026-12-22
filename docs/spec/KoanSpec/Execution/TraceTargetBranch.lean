import VersoManual
import Koan.Execution.TraceTargetBranch
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the target's branch of moves, which shows its whole stream, which renders
`Koan.Execution.TraceTargetBranch` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "The target's branch: readable blocks" =>

:::moduleDocs (fingerprint := "12904847603603882967")
:::

:::readable Koan.exists_seq_of_step (fingerprint := "17767689729752815650")
*Theorem: dependent choice.* Given a first element that meets $`P_0`, and, at
each place $`i`, for each element that meets $`P_i` a next that meets
$`P_{i+1}` and is related to it by $`R_i`, there is a sequence of elements,
each meeting $`P` at its place and related to the next. It follows from the
axiom of choice.
:::

:::readable Koan.Stream.Closed Koan.Stream.Closed.drop Koan.Stream.Closed.avail Koan.Stream.Cons.append Koan.TBranch.pre_succ (fingerprint := "875777988534075145")
*Definition: a closed stream.* A stream is closed when, once it has no act at
a place, it has none at any later place.

*Theorems.* A closed stream after some places is closed, and has acts at
every place before one where it has an act. A trace that shows a stream's
first acts, then a trace that shows acts of the stream after them, shows
acts of the stream. One more move of a branch puts its marked trace at the
end.
:::

:::readable Koan.Module.not_callChain_of_seq (fingerprint := "7334023016371352600")
*Theorem: an endless chain of calls.* A sequence of op lists, each starting
with a call of a function whose entry block is the next, starts no chain of
calls of any length: a chain ends at ops that do not start with such a
call.
:::

:::readable Koan.TBranchT Koan.TGood.branch (fingerprint := "7774542620539384421")
*Definition: a branch of the target.* Configurations $`c_0, c_1, \ldots`,
each going on to the next by a move of the marked trace $`t_i` with fuel
$`F_i`, each showing the stream $`T_i` with the deadlines $`K_i` at
unboundedly many budgets, where $`T_{i+1}` and $`K_{i+1}` are $`T_i` and
$`K_i` after the move, whose acts are acts of $`T_i`, and each deadline past
them at least its steps.

*Theorem.* Under the hypotheses of the pigeonhole step, a configuration whose
run shows a stream at unboundedly many budgets starts a branch of the target,
by the pigeonhole step at each configuration and dependent choice.
:::

:::readable Koan.TBranchT.stream_eq Koan.TBranchT.cons_pre Koan.TBranchT.exhaustive Koan.TBranchT.acts_eq Koan.TBranchT.tShows (fingerprint := "5856852046409876281")
*Theorems: the branch shows its whole stream.* The stream of $`c_{i+j}` is
that of $`c_i` after the acts of the $`j` moves between them, and the moves
from $`c_i` show acts of its stream. Each act of the stream of $`c_i` is
shown by some moves from it. Otherwise the moves from some configuration on
would show no act, each deadline would then cap their steps, so from some
move on each would show no step. A move with no step enters a callee, so
from there the ops start an endless chain of calls, and a run of such ops,
the places of a call showing nothing, shows nothing at any budget (`Func.traceOps_silent`), against the act still
due.

So the acts of the moves from $`c_i` are its stream, when that stream is
closed, and each configuration of the branch shows its stream at every
budget, with the deadlines of the moves from it.
:::
