import VersoManual
import Koan.Execution.TraceCallsAllowed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on every return and UB of the target,
allowed call by call, which renders `Koan.Execution.TraceCallsAllowed`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Every return and UB of the target, allowed, call by call: readable blocks" =>

:::moduleDocs (fingerprint := "10394131452731740053")
:::

:::readable Koan.Func.traceOps_tAllowed (fingerprint := "10394131452731740053")
*Theorem: every return and UB of the target, allowed.* Let every call name
the same function in both modules or a traced black box, and the source
declare each symbol that the target declares. Let every op with no callee be
monotone in the traced layer of marked traces,
among the ops of the source module's functions, of $`f` and of the ops
$`os`, and the external-call rule at each of their other ops, under an
agreement of external calls. Let what a call does at the places of a signature be monotone, and give
results monotone once the frame is left, and be the default wherever a
tail call reaches a black box (#293). A nonterminator with no callee uses its own
operation agreement on the operands and traced states. Then, from environments
$`\rho \sqsubseteq \rho'` and traced states $`s \sqsubseteq s'` whose
configurations are paired in a guard under that agreement,
each path of the target's run of
$`os` at any budget is allowed at some budget by the source's run of the
same ops, comparing acts, and the traced states once the innermost frame
is left: a tail call's callee keeps its frame, and a black box speaks only
of the traced state after it. The source takes, at each step, the step that
the guard picks; at an external call, the guard's call where the two calls
agree shows that the source has a matching step. At a changed callee its selected call meets the
black-box entry condition. A callee's return at the
budget $`N_1` and the rest's at $`N_2` give the whole's at
$`N_1 + N_2 + \delta + 1`, where $`\delta` is the steps the call takes
before its callee's.
:::
