import VersoManual
import Koan.Core.Trace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core's traced runs, which renders
`Koan.Core.Trace` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The core's traced runs: readable blocks" =>

:::moduleDocs (fingerprint := "17290681696914474216")
:::

:::readable Koan.Core.extCall_progress (fingerprint := "13303384156116994220")
*Theorem.* The core satisfies the traced progress obligation at every layout and naming. The world can return poison at each result type with no actions from every state, and the reply reader admits only the requested types.
:::

:::readable Koan.Core.instDialectTrace Koan.Core.instInhabitedAnswer (pin := Koan.Core.traceExtCall) (fingerprint := "3262905170329708244")
*Semantics.* Each ordinary op computes its result, exit or callee from the
memories of the traced state. A call to a declaration shows the symbol,
arguments and reachable escaped memory to the world, then runs the world's
memory actions and reads its reply. The default answer is empty.
:::

:::readable Koan.ExtAgree.escaped (fingerprint := "16656595883086519013")
*Agreement at an external call.* From each of the two states, let escape
the allocations reached by the corresponding arguments and earlier escapes.
The resulting lists must agree position by position. Each position is a
handle that a world action or reply may use.
:::

:::readable Koan.Core.opLiftsMem Koan.Core.traceOpsMonotone Koan.Core.opsTraceFinite (fingerprint := "3792817372065809367")
*Theorems.* Ordinary core ops lift their memory rules, including their
monotonicity and finiteness. At a declaration the source matches a target
outcome when the selected calls agree on their ordered escapes. Fixing the
world's answer fixes the possible reply and actions at that call.
:::

:::readable Koan.Core.trace_args_isRefinedBy Koan.Core.trace_args_isRefinedBy_world (fingerprint := "13477745069402558048")
*Refined arguments.* Start the same function on refining arguments and
the same initial memory. An entry guard selects matching source paths with
equal ordered escapes at declaration calls. Under this condition each
target outcome, including divergence, is allowed by a source outcome.
The comparison holds at each world, preserving its answers.
:::

:::readable Koan.Core.trace_replaceBody_isRefinedBy_of_from Koan.Core.trace_replaceBody_isRefinedBy_of_from_world (fingerprint := "7785176493843936047")
*Replacing a callee.* Assume that the new body refines the old body on
identical arguments from every traced state, including previously escaped
allocations. Each other caller has a guard that supplies a guard for the
old body's selected entries. Its observable runs then refine in the same
direction, also at each world.
:::
