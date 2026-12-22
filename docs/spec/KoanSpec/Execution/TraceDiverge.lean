import VersoManual
import Koan.Execution.TraceDiverge
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on refined arguments over traced runs, divergence included, which renders
`Koan.Execution.TraceDiverge` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Refined arguments over traced runs, divergence included: readable blocks" =>

:::moduleDocs (fingerprint := "14570094295661505795")
:::

:::readable Koan.Func.traceRuns_exhausted_iff Koan.Func.traceRuns_exhausted_iff_from Koan.Func.traceRuns_truncates Koan.Func.traceRuns_finitelyMany (fingerprint := "661906696485152258")
*Theorems.* A path of a function's traced runs that runs out of fuel is a
path of its entry block's ops, in a frame from the memories that hold
$`L`'s starting allocations, with nothing escaped, that runs out of fuel after the same marked trace, and a
path of its traced runs from that traced state (those of the section on
refined arguments from a given traced state) that does so. When what a
call does at the places of a signature shows nothing, the traced runs of a
function truncate, with any $`W > 0` that
exceeds the length of every chain of calls of the module by at least two.
When every op that runs by its own rule, every external call and every
rule that picks a callee, and what a call does at each place of a
signature, has finitely many outcomes, given
the world's answers, they have finitely many traces at each budget. Both hold because they hold
of the traced runs from a traced state.
:::

:::readable Koan.Func.traceRuns_isRefinedBy_of_args (fingerprint := "4765840068869056074")
*Theorem: refined arguments over traced runs.* For a dialect whose ops
show events, let every op with no callee of $`f` and
of the module's functions be unconditionally monotone in the traced layer,
including the rule at each external call, every op and every
external call have finitely many outcomes given the world's answers (the hypothesis the human
ruled on 2026-11-20, in its form by position), the dialect's hooks show
nothing, have finitely many outcomes and be monotone, and refinement of values be transitive. Then on arguments
$`\vec{v} \sqsubseteq \vec{v}'`, a poison by any value, at $`\ell`,
$`\rho`, $`L`, $`\mu` and any rule for addresses,

$$`\mathrm{traceObservable}(f(\vec{v})) \sqsubseteq \mathrm{traceObservable}(f(\vec{v}'))`

returns, UB, silent divergence and acts forever included.
:::
