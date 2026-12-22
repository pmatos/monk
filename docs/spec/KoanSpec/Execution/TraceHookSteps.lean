import VersoManual
import Koan.Execution.TraceHookSteps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on places of a call that show no step, which renders
`Koan.Execution.TraceHookSteps` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The places of a call show no step: readable blocks" =>

:::moduleDocs (fingerprint := "4584265396146498150")
:::

:::readable Koan.NoStep Koan.NoStep.bindRelation Koan.NoStep.mapActs (fingerprint := "11506561479653485667")
*Definition and theorems: a computation that shows no step.* A
computation of the layer of marked traces shows no step when every path of
it, from every state, shows no step. `pure` shows none, and a sequence of
two that show none shows none. A computation of the traced layer, each act
of its traces made an act of the marked trace, shows no step.
:::

:::readable Koan.HooksNoStep Koan.HooksNoStep.of_default Koan.Silent.noStep Koan.HooksSilent.noStep Koan.HooksNoStep.places Koan.DialectTrace.stepAt_hooksNoStep (pin := Koan.DialectTrace.stepAt) (fingerprint := "7775537452238886760")
*Definition and theorems: places that show no step.* What a call does at
each place of a signature shows no step, on any path and from any state.
The default hooks show none; a computation that shows nothing shows no
step, so places that show nothing show none; and the places of a whole
signature show none when each does. In the traced layer of marked traces
each place of a call shows its acts and no step, whatever the dialect's
hooks: a place is not an op, and only ops, external calls and the rules
that pick callees take a step.
:::

:::readable Koan.Func.traceCall_ret_ticks Koan.Func.TCallPath.ticks Koan.Func.traceTail_ticks (pin := Koan.Func.TCallPath) (fingerprint := "6939419875744220068")
*Theorems: a call shows its callee's steps.* When the places show no step,
a traced call that returns does so because its callee's ops return with the
same fuel left, from the traced state after the slots and the arguments,
with a marked trace of as many steps as the call's. Each way a traced call
ends shows as many steps as the end of its callee's ops, or none when it
hits UB at a place before them. A traced tail call ends as its callee's ops
do, from the traced state after the arguments, after a trace of no step, or
hits UB where the callee receives them, with no step. The theorems that
count the steps of a run use this where they once took the default hooks.
:::
