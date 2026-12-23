import VersoManual
import Koan.Execution.CallbackBudget
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Replaying a callback at a larger budget" =>

:::moduleDocs (fingerprint := "4452984458977431066")
:::

:::readable Koan.CallInteraction.Budget Koan.CallInteraction.Up Koan.CallInteraction.Up.ret Koan.CallInteraction.Up.exhausted Koan.CallInteraction.Up.stuck (fingerprint := "10445919010251502502")
A larger budget can replay a completed path. The path produces the same acts and the same result or fault. A return leaves exactly the extra fuel unused. Exhaustion and a stuck result supply no completed observation to replay.
:::

:::readable Koan.CallInteraction.Up.bind Koan.CallInteraction.Up.bindResult Koan.CallInteraction.Up.frame Koan.CallInteraction.Up.tail Koan.CallInteraction.Up.callWith Koan.CallInteraction.Up.tailBody (fingerprint := "4325945802828155505")
Sequencing preserves replay when a prior result supplies the same values. Opening and leaving a program frame preserves the final visible state and the increase in residual fuel, and so does running a tail call’s callee in its caller’s place. A {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] replays when its callee's bodies do.
A tail call's hop keeps it when its callee's bodies do.
:::

:::readable Koan.CallInteraction.exchange_up Koan.CallInteraction.runOps_up (fingerprint := "17202383648716317950")
Replay follows all calls, including a declaration that invokes a Koan function and then receives its return. Increasing the initial fuel preserves each selected response and the trace of the resumed declaration.
:::

:::readable Koan.CallInteraction.interactCall_up (fingerprint := "11232548979584171044")
An interactive call keeps its paths at a larger budget when the world's rule does: a marked declaration's frame runs the same slots, copies and results around it, at either budget.
:::
