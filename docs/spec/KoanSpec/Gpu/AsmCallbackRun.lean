import VersoManual
import Koan.Gpu.AsmCallbackRun
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "One scripted world for calls, callbacks, volatile accesses and assembly" =>

:::moduleDocs (fingerprint := "8124394373349750989")
:::

:::readable Koan.Gpu.AsmCallback.Scripted Koan.Gpu.AsmCallback.volatilePhase Koan.Gpu.AsmCallback.volatileRead_fits Koan.Gpu.AsmCallback.Fits (fingerprint := "8674040776627488280")
A scripted run with callbacks and assembly records the phases of callback traces whose answers have a slot for an assembly fault. An answered volatile access is an ordinary phase at its own position, inside the enclosing external call when it runs in a callback, and its answer returns. The world's callback reader accepts the phase that its own plain answer to a volatile access produced. A word fits a phase in two ways. The callback reader reads it as that call's answer, as a callback request or as a volatile answer. Or the assembly reader reads it, at the block's result types, as the phase's assembly response, which may be the fault that the block declares.
:::

:::readable Koan.Gpu.AsmCallback.scriptDenote Koan.Gpu.AsmCallback.scriptHooks Koan.Gpu.AsmCallback.opRules (fingerprint := "7513451881369054264")
The scripted rules work at a keyed oracle and have three branches. An assembly block answers from the world's assembly reader when it is observable, and from its keyed row when it is not. A volatile access reads a plain answer through the callback reader. Every other op follows its memory rule. All three take their words from the same cursor. The scripted rule's hooks are the defaults: no slot, and each argument and result as it is. Each scripted rule follows the traced rule of the callback runs at the same oracle, with the combined fit.
:::

:::readable Koan.Gpu.AsmCallback.run_sound Koan.Gpu.AsmCallback.worldTree (fingerprint := "14925960372406638245")
Every path of the scripted run that returns, exhausts its budget, gets stuck or faults follows the relational callback run at the same oracle. It invokes the same functions on the same typed values and keeps every phase of its nested trace. The executable world tree runs a function of an unmarked module from the module's start memories. It follows the script at every external call, callback request, volatile access and observable assembly block, and re-enters the same function interpreter for a callback. One keyed oracle serves the whole run, at every callback depth.
:::
