import VersoManual
import Koan.Execution.CallbackPace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The pace of a callback run" =>

:::moduleDocs (fingerprint := "6068846167969722246")
:::

:::readable Koan.CallInteraction.RetLe Koan.CallInteraction.RetLe.mono Koan.CallInteraction.RetLe.after Koan.CallInteraction.RetLe.map Koan.CallInteraction.RetLe.of_notStuck Koan.CallInteraction.Paced (fingerprint := "17172812991230495428")
A return is paced from `n` steps of fuel when the steps it leaves and the steps of its marked trace are together at most `n`. Other ways of ending are not constrained.
:::

:::readable Koan.CallInteraction.Paced.mono Koan.CallInteraction.Paced.ret Koan.CallInteraction.Paced.exhausted Koan.CallInteraction.Paced.stuck Koan.CallInteraction.Paced.liftExcept_bind Koan.CallInteraction.Paced.lift_bind Koan.CallInteraction.Paced.bindResult Koan.CallInteraction.Paced.frame Koan.CallInteraction.Paced.tail Koan.CallInteraction.Paced.callWith Koan.CallInteraction.Paced.tailBody (fingerprint := "8169417441079883107")
An action that shows at most `c` steps, followed by a part paced from `m`, is paced from `m + c`. After a part that returns with `k` steps left, the rest only has to be paced from `k`. Frames do not change the pace. A tail call is paced from its budget when its callee's runs are and the place that gives the callee its arguments shows no step.
:::

:::readable Koan.CallBoundary.ticks Koan.CallInteraction.exchange_paced (fingerprint := "7534893964887778214")
The world’s response to a call’s arguments shows one step, the call’s own. Its response to a callback’s return shows none. So an exchange with the world is paced from its budget, plus the step that its first response may show.
:::

:::readable Koan.CallInteraction.OneStep Koan.CallInteraction.OneStep.response Koan.CallInteraction.OneStep.calls Koan.CallInteraction.OneStep.tails (fingerprint := "16452613041026624720")
Every path of every op, and of every rule that picks a callee, shows exactly one step. Every response of the world, UB included, shows the steps of its phase. Take a call or tail call with `n` steps of fuel after its op’s own. If it leaves `k` of them to its callee, it shows `n - k` steps before the callee: one when a rule picks the callee, none when the callee is fixed.
:::

:::readable Koan.CallInteraction.program_paced Koan.CallInteraction.enter_paced (fingerprint := "1571631906059395396")
Under that condition, and when what a call does at the places of a signature shows no step, every return of a program with callbacks and of an entered function is paced from its budget. Each step it shows took a step of fuel.
:::

:::readable Koan.CallbackWorld.mark_ticks Koan.CallbackWorld.marked_oneStep (fingerprint := "15521055964923333718")
The marked runs with callbacks meet the condition. Each op, each rule that picks a callee and each response to a call’s arguments shows exactly one step, and each response to a callback’s return shows none.
:::

:::readable Koan.CallInteraction.Paced.interactCall (fingerprint := "4354808890535209821")
An interactive call is paced from a budget when the world's rule is, on all arguments and result types, and the hooks of a marked declaration's frame show no step.
:::
