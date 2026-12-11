import VersoManual
import Koan.Execution.LeavesAtMost
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the bound on the steps a run leaves,
which renders `Koan.Execution.LeavesAtMost` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "A run leaves at most its budget: readable blocks" =>

:::moduleDocs (fingerprint := "2790169779496651793")
:::

:::readable Koan.LeavesAtMost (fingerprint := "6138989882158174105")
*Definition: a computation that leaves at most $`n` steps.* A run of the
ops of a block, when it returns, ends with the values $`a` it returns and
the steps of fuel $`k` it leaves: the result $`\mathsf{ret}~(a, k)`. A
computation $`x` of such results _leaves at most $`n` steps_ when each of
its returns leaves at most $`n`:

$$`\begin{aligned} & \mathrm{leaves}_{\le n}(x) \\ \iff\ & \forall a, k.\ x \leadsto \mathsf{ret}~(a, k) \implies k \le n \end{aligned}`

Here $`x \leadsto r` says that $`x` may end with the result $`r`
({ref "The-koan-specification--Execution--Reading-a-run-path-by-path"}[reading a run path by path]).
A callee gives its caller back the steps it leaves, and the caller goes on
with the smaller of those and its own; this bound shows that the callee
never gives back more than it got.
:::

:::readable Koan.LeavesAtMost.bind Koan.LeavesAtMost.of_stuck Koan.LeavesAtMost.exhausted Koan.LeavesAtMost.ret Koan.LeavesAtMost.mono Koan.LeavesAtMost.callBody Koan.LeavesAtMost.callWith Koan.LeavesAtMost.tailBody (fingerprint := "3509044375002354071")
*Theorem: leaving at most $`n` steps, piece by piece.* For every budget
$`n`:

* $`x \mathbin{>\!\!>\!\!=} g` leaves at most $`n` steps when $`g\,b` does
  for every result $`b` that $`x` may end with.
* A check that is stuck, for any reason, leaves at most $`n` steps: it
  returns nothing.
* $`\{\mathsf{ok}~\mathsf{fuel\_exhausted}\}`, a run out of fuel, leaves
  at most $`n` steps: it returns nothing.
* $`\{\mathsf{ok}~(\mathsf{ret}~(a, k))\}` leaves at most $`n` steps when
  $`k \le n`.
* A computation that leaves at most $`n` steps leaves at most $`n'` steps,
  for every $`n' \ge n`.
* What a
  {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call]
  does once its callee is entered leaves at most $`n` steps when its
  callee's body does: the places of its signature return no steps of
  their own, and the call returns what its callee's body leaves. So does
  a call, when its callee's bodies do.

These are the pieces from which the interpreter builds a run of ops, so
the bound can be followed through a run step by step.
So does a tail call's hop.
:::

:::readable Koan.Func.runOps_left_le (pin := Koan.Func.runOps) (fingerprint := "14636353103648064170")
*Theorem: a run gives back at most the fuel it was given.* For every module
$`M`, budget $`n`, function $`f`, environment $`E` and list of ops
$`o^*`, the run $`\mathrm{run}_M(n, f, E, o^*)` leaves at most $`n` steps.

Here $`\mathrm{run}_M(n, f, E, o^*)` is the interpreter's run, in the set
monad, of the ops $`o^*` of a block of $`f`, then of the blocks that
control goes to, in the environment $`E`, with $`n` steps of fuel. Each op
takes one step, and an op whose rule picks its callee one more for its
call; a return leaves the steps that remain; a call runs its
callee with the steps that remain, and goes on with the smaller of the
callee's leftover $`k` and those steps; a call to a declaration goes on
with the steps that remain.

It holds whatever the ops do, by induction on $`n`: a callee runs with
fewer steps than its caller had, so it gives back at most those. So the
smaller of the two is always $`k`, and a caller goes on with exactly the
steps its callee leaves. The proof of
{ref "The-koan-specification--Execution--The-runs-of-a-function___-and-fuel-monotonicity"}[fuel monotonicity]
needs that.
:::
