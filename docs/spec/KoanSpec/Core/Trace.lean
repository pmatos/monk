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

:::moduleDocs (fingerprint := "3372853778811933138")
:::

:::readable Koan.Core.extCall_progress (fingerprint := "13303384156116994220")
*Theorem.* The core satisfies the traced progress obligation at every layout and naming. The world can return poison at each result type with no actions from every state, and the reply reader admits only the requested types.
:::

:::readable Koan.Core.instDialectTrace Koan.Core.instInhabitedAnswer (pin := Koan.Core.traceExtCall) (fingerprint := "11196266260389919371")
*Semantics.* A volatile access checks its address and presents a request. Each ordinary op computes its result, exit or callee from the
memories of the traced state, and so does what a call does at each place
of a signature. A call to a declaration shows the symbol,
arguments and reachable escaped memory to the world, then runs the world's
memory actions and reads its reply. The default answer is empty.
:::

:::readable Koan.Core.traceHooksLift Koan.Core.traceHooksLaws Koan.Core.traceHooksDefaultOn (fingerprint := "5545524628606844428")
*Theorems: the core's places in the traced layer.* A call of the core runs
its $`\mathsf{byval}` and $`\mathsf{sret}` copies in the traced layer by
lifting their rules with memory. So its places show nothing, have finitely
many outcomes and are monotone, the laws that the traced theorems ask; and
they do the default at the places of functions with no such marker, as
the theorems that replace a callee ask of the module's functions until a
black box can speak of a tail call (#293).
:::

:::readable Koan.ExtAgree.escaped Koan.Core.traceAgree (fingerprint := "6245947457338353000")
*Agreement at a world interaction.* From each of the two states, let escape
the allocations reached by the corresponding arguments and earlier escapes.
The resulting lists must agree position by position. Each position is a
handle that a world action or reply may use. A volatile store compares the
grants from its stored value. Its destination alone grants no handle.
:::

:::readable Koan.Core.opLiftsMem Koan.Core.opFollowsMem Koan.Core.traceOpMonotone Koan.Core.traceOpsMonotone Koan.Core.opsTraceFinite (fingerprint := "8584336891743110967")
*Theorems.* Ordinary core ops lift their memory rules, including their
monotonicity and finiteness. At a declaration the source matches a target
outcome when the selected calls agree on their ordered escapes. Fixing the
world's answer fixes the possible reply and actions at that call.
:::

:::readable Koan.Core.trace_args_isRefinedBy Koan.Core.trace_args_isRefinedBy_world (fingerprint := "11562256104428169394")
*Refined arguments.* Start the same function on refining arguments and
the same initial memory. An entry guard selects matching source paths with
equal ordered escapes at declaration calls and equal grants from the
stored values of volatile stores. Under these conditions each
target outcome, including divergence, is allowed by a source outcome.
The comparison holds at each world, preserving its answers.
:::

:::readable Koan.Core.trace_replaceBody_isRefinedBy_of_from Koan.Core.trace_replaceBody_isRefinedBy_of_from_world (fingerprint := "8670631591487215378")
*Replacing a callee.* Assume that the new body refines the old body on
identical arguments from every traced state, including previously escaped
allocations. Each other caller has a guard that supplies a guard for the
old body's selected entries. Its observable runs then refine in the same
direction, also at each world. Until a black box can speak of a tail call
(#293), the module's functions hold no $`\mathsf{byval}` or
$`\mathsf{sret}` marker (`Core.copyFree`).
:::
