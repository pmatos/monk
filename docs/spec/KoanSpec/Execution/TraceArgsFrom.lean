import VersoManual
import Koan.Execution.TraceArgsFrom
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on refined arguments over traced runs
from a given traced state, which renders `Koan.Execution.TraceArgsFrom`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Refined arguments over traced runs from a given traced state: readable blocks" =>

:::moduleDocs (fingerprint := "11767811772307348948")
:::

:::readable Koan.Func.traceRunsFrom_tAllowed Koan.Func.traceRunsFrom_ret_allowed Koan.Func.traceRunsFrom_ub_allowed (fingerprint := "2385718830313770055")
*Theorems: returns and UB from a traced state, call by call.* For a dialect
whose ops show events, let the target module $`M'` run each call in the
traced layer as the source $`M` does, and every op with no callee of $`f` and of
$`M`'s functions be monotone in the traced
layer. Let operations running their own rules and external calls be monotone under
their respective agreements, and the entries be paired in a guard that supplies them and each black box's entry
condition, and let the dialect's hooks meet their laws (they show nothing,
have finitely many outcomes and are monotone) and do the default at the places of
$`f` and of both modules' functions wherever a tail call reaches a black
box (#293). On arguments $`\vec{v} \sqsubseteq \vec{v}'` and from traced states
$`s \sqsubseteq s'`, each path of $`f`'s entry block's ops in its frame in
$`M'` is allowed at some budget by $`f`'s in $`M`. So each
$`\mathsf{ret}~t'~(\vec{w}', s_1')` of the traced runs of $`f` in $`M'`
from $`s'` is allowed by UB after a refined prefix of $`t'`, or by some
$`\mathsf{ret}~t~(\vec{w}, s_1)` in $`M` from $`s` with
$`t \sqsubseteq t'`, $`\vec{w} \sqsubseteq \vec{w}'` and
$`s_1 \sqsubseteq s_1'`; and each $`\mathsf{ub}~t'~r'` by UB after a
refined prefix of $`t'`.
:::

:::readable Koan.Stream.IsRefinedBy.closed (fingerprint := "17030550585141538879")
*Theorem.* A stream refined by a closed stream is closed.
:::

:::readable Koan.Func.traceRunsFrom_isRefinedBy_of_calls (fingerprint := "15683687694347718878")
*Theorem: refinement when calls are refined.* For a dialect whose ops show
events, let $`M'` run each call in the traced layer as $`M` does, every op with
no callee of $`f` and of $`M`'s functions be
monotone in the traced layer,
with operations and external calls monotone under their respective agreements, and every op and
external call have finitely many outcomes given the world's answers.
Suppose the entry pair has a guard that supplies the agreement at external
calls and the black-box condition at replaced callees, and let the
dialect's hooks meet their laws, and do the default at the places
of $`f` and of both modules' functions wherever a tail call reaches a
black box (#293).
On arguments $`\vec{v} \sqsubseteq \vec{v}'`, a poison by
any value, and from traced states $`s \sqsubseteq s'`, the traced runs of
$`f` in $`M'` from $`(\vec{v}', s')` refine those of $`f` in $`M` from
$`(\vec{v}, s)`, the traced state each return ends in included. A return or
UB is allowed call by call; a divergence, silent or with acts forever, by
divergence across black boxes.
:::

:::readable Koan.Func.traceRunsFrom_isRefinedBy_of_args (fingerprint := "7246563413158010229")
*Theorem.* In one module every lookup finds the same callee on both sides.
If the arguments and traced states refine, their entries are guarded and
the dialect's hooks meet their laws,
the two runs refine, including their return states, UB, silent divergence
and infinite event traces. This is the preceding theorem applied with the
same module twice.
:::
