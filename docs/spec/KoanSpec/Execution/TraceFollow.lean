import VersoManual
import Koan.Execution.TraceFollow
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a source configuration that follows a target's, which renders
`Koan.Execution.TraceFollow` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "The source follows the target: readable blocks" =>

:::moduleDocs (fingerprint := "12553697994282488202")
:::

:::readable Koan.TCfg.Allows Koan.TCfg.Follows (fingerprint := "9876813586280826384")
*Definition: the source allows a stream.* A source configuration $`c` in
$`M` allows the stream $`T` when it hits UB at some budget after acts refined
by the first acts of $`T`, or shows at every budget some stream $`S` refined
by $`T`.

*Definition: following.* The source configuration $`c` follows the target
configuration $`c'` when both run the same ops of the same function, $`c`'s
environment and traced state are refined by $`c'`'s, and the function and the
ops still to run are monotone in the traced layer where they run by their
own rule, and the external-call rule is where they call a symbol.
The two configurations belong to the chosen guard. The external-call rule
needs monotonicity only under that guard's agreement.
:::

:::readable Koan.Stream.ShowsRefined.of_prefix Koan.Stream.cat_nil Koan.TShows.congr (fingerprint := "10345692709821359466")
*Theorems.* A trace refined by a prefix of $`l'` is refined by the first acts
of $`l' \cdot T`, for every $`T`. No acts, then $`T`, is $`T`. A run shows a
stream when another with the same paths does.
:::

:::readable Koan.TCfg.Allows.lift Koan.TCfg.exh_iff_traceFrom (fingerprint := "5442012084767987638")
*Theorems.* When every path of every op and
of every external call shows exactly one step, and what a call does at the
places of a signature shows nothing, a source that
allows $`T_1` after a move of the marked trace $`t` allows
$`\mathrm{acts}(t') \cdot T_1` before it, when
$`\mathrm{acts}(t) \sqsubseteq \mathrm{acts}(t')`. The paths that run out of
fuel of a callee's entry block, from a traced state with a frame entered, are
those of its traced runs from that traced state, after one of its call's
entries; when the callee's places do the default, the entry with the callee's environment of
its arguments.
:::

:::readable Koan.TCfg.call_tStep Koan.TShows.mono Koan.TCfg.exh_iff_traceFrom_default (fingerprint := "15567733985864391509")
*Theorems: a call goes on to its callee's runs.* When every path of every
op shows exactly one step, a configuration whose first op calls a function
goes on, by a move of runs, to the function's traced runs from the traced
state the call reaches, its entries included. A run that shows a stream
shows it from paths of a run that has them. When the callee's places do the default, the paths of a callee's entry block that run out of fuel, from the traced state
with a frame entered, are those of its traced runs.
:::
