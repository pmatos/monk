import VersoManual
import Koan.Execution.CallbackTails
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A tail call in the caller’s place" =>

:::moduleDocs (fingerprint := "8565976905450855250")
:::

:::readable Koan.CallInteraction.enterEnd Koan.CallInteraction.enterEnd_notStuck Koan.CallInteraction.tail_iff_enter Koan.CallInteraction.enter_ok (fingerprint := "12851712879407010505")
A tail call’s callee runs from the state with the caller’s frame left and a fresh one entered. Each path that does not hit UB ends with the callee’s frame left and an empty one entered. That is the callee’s ordinary dispatch from the state with the caller’s frame left, followed by entering an empty frame.
:::

:::readable Koan.CallInteraction.TailSelected Koan.CallInteraction.TailSite Koan.CallInteraction.tail_allowed (fingerprint := "17542584378470434760")
A source tail call that a target tail call selects names the same symbol, on arguments, after acts and from a state that the target’s refine. Its local contract compares the two callees’ dispatches from the states with the caller’s frame left. A source path that the contract gives becomes a path of the source caller, after the acts of the selection.
:::
