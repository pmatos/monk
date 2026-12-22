import VersoManual
import Koan.Execution.TraceRunsFrom
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Traced runs from a given traced state: readable blocks" =>

:::moduleDocs (fingerprint := "7011495505471917982")
:::

:::readable Koan.Func.traceRunsFrom Koan.Func.traceRunsFrom_truncates Koan.Func.traceRunsFrom_finitelyMany (fingerprint := "10341202657420671676")
*Definition: a function's traced runs from a traced state.* At $`\ell`,
$`\rho` and $`L`, the traced runs of $`f` in $`M` from given traced states
run $`f` on each argument vector from each traced state, each op that runs
by the dialect's rule showing a step before it, and return its values with
the traced state each return ends in.

*Theorems.* When what a call does at the places of a signature shows
nothing, they truncate, with any $`W > 0` that exceeds the length of
every chain of calls of the module by at least two. When every op that
runs by its own rule, every external call, every rule that picks a
callee and what a call does at each place of a signature
has finitely many outcomes given the world's answers, they
have finitely many traces at each budget.
:::

:::readable Koan.Func.traceRunsFrom_path_allowed (fingerprint := "5940125693121107325")
*Theorem.* For a dialect whose operations, external calls and call hooks are unconditionally
monotone, run one function in one module from two pairs of arguments and
traced states ordered by refinement. Each target path that returns, exhausts
its fuel or reaches UB is allowed by a source path at the same budget.
:::
