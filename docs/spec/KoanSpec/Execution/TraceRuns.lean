import VersoManual
import Koan.Execution.TraceRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on traced runs, which renders
`Koan.Execution.TraceRuns` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Traced runs: readable blocks" =>

:::moduleDocs (fingerprint := "11474366051841978159")
:::

:::readable Koan.Step Koan.Step.acts Koan.Step.actsOf Koan.Step.upTo (fingerprint := "16132953745796555756")
*Definition: a marked trace.* A marked trace is a list of steps
$`\mathsf{tick}` and acts. Its acts, $`\mathrm{acts}(m)`, are its trace,
the steps removed. What it shows in its first $`N` steps,
$`m|_N`, is its elements before its step $`N + 1`.
:::

:::readable Koan.Step.actsOf_upTo_prefix Koan.Step.actsOf_upTo_eq_nil (fingerprint := "6433013806817689121")
*Theorem: the first steps show a prefix.* The acts of $`m|_N` are a prefix
of the acts of $`m`. So a marked trace with no act shows none in its first
steps.
:::

:::readable Koan.TRun Koan.traceObservable (fingerprint := "7755029648266195309")
*Definition: a traced run.* A traced run at one budget is the set of the
ways it may end, each with its marked trace: a result or a stuck path, or UB
with its reason.

*Definition: traced observable behaviour.* For a run $`R_n` at each budget
$`n`, its traced observable behaviour holds:

* $`\mathsf{ret}~t~o` and $`\mathsf{ub}~t~r` when some budget reaches them
  with a marked trace whose acts are $`t`;
* $`\mathsf{diverge}~t` when there is a number $`N` of steps such that, at
  every budget $`n`, the run can run out of fuel with a marked trace $`m`
  whose acts are a prefix of $`t`, and $`\mathrm{acts}(m|_N) = t` when
  $`N \le n`;
* $`\mathsf{reacts}~T` when there are numbers $`K(k)` of steps such that, at
  every budget $`n`, the run can run out of fuel with a marked trace $`m`
  whose acts are a prefix of $`T`, and $`m|_{K(k)}` has at least $`k` acts
  whenever $`K(k) \le n`.

The steps date the acts. Without them, a run that can return arbitrarily
late after its last act would also fall silent after it, and a run that can
show arbitrarily many acts before it returns would also show acts forever.
When every choice, the answers to an event among them, has finitely many
options, the paths that meet one of these conditions at every budget are,
by König's lemma, the prefixes of one infinite path that shows $`t` and then
falls silent, or shows $`T`.
:::

:::readable Koan.TRun.NoActs Koan.traceObservable_of_noActs (fingerprint := "14564039374116259647")
*Definition: a run that shows no act.* A traced run $`R` shows no act and
ends as the run $`s` of the set monad when none of its marked traces holds
an act, it has a path that ends with the result $`x` exactly when $`s` has
$`\mathsf{ok}~x`, and one that ends in UB for the reason $`r` exactly when
$`s` has $`\mathsf{ub}~r`.

*Theorem: with no act, the traced behaviour is the behaviour.* The traced
observable behaviour of runs that show no act is the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[observable behaviour]
of the runs they end as, each outcome with an empty trace. Divergence is
silent from the start, and the run shows no infinite trace.
:::

:::readable Koan.FuncTraceRuns Koan.FuncTraceRuns.IsRefinedBy (pin := Koan.FuncTraceRuns.instHRefinement) (fingerprint := "8239824357393540680")
*Definition: the traced runs of functions.* The traced runs of a function
are its traced run on each argument vector at each budget. A target
function refines a source function when, on every argument vector, its
traced observable behaviour refines the source's.
:::

:::readable Koan.FuncTraceRuns.isRefinedBy_refl Koan.FuncTraceRuns.isRefinedBy_trans Koan.FuncTraceRuns.isRefinedBy_iff_of_noActs (fingerprint := "2080689265208311251")
*Theorem: refinement of traced functions is a preorder.* It is reflexive
and transitive when refinement of acts and of observations is.

*Theorem: with no act, traced refinement of functions is refinement.*
Traced functions that show no act refine exactly when the functions whose
runs they end as {ref "The-koan-specification--Execution--Refinement"}[refine].
:::

:::readable Koan.FuncTraceRuns.isRefinedBy_iff_world (fingerprint := "4522900934382416704")
*Theorem: refinement of traced functions holds for every world.* A target
function refines a source function exactly when, on every argument vector
and at every world, each outcome that the target shows at that world is
allowed by an outcome of the source, which shows the same answers.
:::
