import VersoManual
import Koan.Core.ScriptCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Answering a declared call" =>

:::moduleDocs (fingerprint := "12678440278613107264")
:::

:::readable Koan.Core.answerCall Koan.Core.traceExtCall_iff_answerCall Koan.Core.answerCall_reply (fingerprint := "10911676014610467840")
At a call, first extend the escaped list with the allocations reachable from the arguments. The event shows this state to the world. Apply the scripted memory actions in order, then resolve exactly one reply value per result type in the resulting state. Every successful response is an act admitted by the core’s external-call rule, and every act admitted by that rule comes from such a response. The act records the original reply in world handles.
:::
