import VersoManual
import Koan.Execution.RefineDown
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on running out of fuel, followed back,
which renders `Koan.Execution.RefineDown` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Running out of fuel, followed back: readable blocks" =>

:::moduleDocs (fingerprint := "11762835360489984850")
:::

:::readable Koan.Func.runOps_allowedBelow (pin := Koan.AllowedBelow) (pin := Koan.CallsRefined) (pin := Koan.MonotoneOps) (pin := Koan.Func.OpsMonotone) (fingerprint := "16182684375305407173")
*Theorem: every path of the target that runs out of fuel or returns is
allowed by the source at a budget.* Let the target module $`M'` run each
call as the source $`M` does, with the bound $`\beta`: each symbol names
the same function in both, or a {ref "The-koan-specification--Execution--Calls-as-black-boxes"}[black box], $`M` declares each symbol
that $`M'` declares, and $`M'` can call each symbol that $`M` can. Let every function of $`M` have
{ref "The-koan-specification--Execution--Returns-and-UB___-followed-back"}[monotone ops].
Then for every budget $`n`, every function $`f` with monotone ops, all
{ref "The-koan-specification--Execution--Refined-environments"}[environments] $`E \sqsubseteq E'`, every list of ops
$`o^*` with monotone ops, and every budget $`N` with

$$`(\beta + 1) \cdot (N + 1) \leq n`

every end $`e'` of the target's run $`\mathrm{run}_{M'}(n, f, E', o^*)`
is allowed at $`N`, with the ratio $`\beta + 1`, by the source
$`m \mapsto \mathrm{run}_M(m, f, E, o^*)`:

* if $`e' = \mathsf{fuel\_exhausted}`, the source runs out of fuel at
  $`N`, or hits UB at some budget;
* if $`e' = \mathsf{ret}~(u'^*, k')`, the source runs out of fuel at
  $`N`, or hits UB at some budget, or returns at $`N` values
  $`u^* \sqsubseteq u'^*`, leaving steps $`k` with
  $`(\beta + 1) \cdot (k + 1) \leq k'`;
* if $`e'` is UB or stuck, nothing is asked.

Calls and recursion are included. With the first case at every budget
$`N`, a target that diverges has a source that diverges or hits UB, which
is the half of refinement that the
{ref "The-koan-specification--Execution--Returns-and-UB___-followed-back"}[previous section]
leaves.

The proof is by strong induction on the target's budget. Each op takes
one step in both runs, a call of the same function included, whose callee
the induction covers, and an op that picks its callee takes one more for
its call in both, so the ratio holds with room to spare. Where the
target's rule picks a callee with no step left for the call, the source's
picks the same one, or is UB, and runs out of fuel there too. A black-box
call is where the budgets part: a callee that returns in the target took
at most $`\beta` steps there, and with the call's own step, at most
$`\beta + 1` steps of the target stand for one or more of the source's.
So the target's path keeps $`\beta + 1` of its steps for each of the
source's, until the source runs out of fuel or hits UB, or to its end.
:::
