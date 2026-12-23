import VersoManual
import Koan.Execution.CallbackFrameCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A marked declaration's call, from inside its frame" =>

:::moduleDocs (fingerprint := "14444549849500191766")
:::

:::readable Koan.CallInteraction.leaveFrame Koan.CallInteraction.leaveCall Koan.CallInteraction.worldRule Koan.CallInteraction.framedCall (fingerprint := "8337127945939180712")
*Definition: what is left of a marked call inside its frame.* Inside the frame of a marked declaration's call, the rest of the call is the world's exchange, run with the world's rule (`worldRule`). Then come the results that the call gives from its answer (`leaveCall`), checked against the result types and taken from the slots and the world's values. Last, the frame is left (`leaveFrame`).
:::

:::readable Koan.CallInteraction.Up.leaveFrame Koan.CallInteraction.leaveCall_up Koan.CallInteraction.framedCall_up (fingerprint := "35516939803018315")
What is left of a framed call that returns at a budget returns at any larger budget too, with the larger left over. This holds for the results it gives and for the frame it leaves.
:::

:::readable Koan.CallInteraction.dispatch_marked Koan.CallInteraction.map_exit_after Koan.CallInteraction.dispatch_framed Koan.CallInteraction.dispatch_framed_bind (fingerprint := "15609445627425969097")
A call of a declaration that the module gives a marked signature dispatches to the frame of that declaration. Each path of what is left of such a call inside its frame is a path of the whole call, after the slots and the arguments that the frame gives. The same holds with whatever the caller does next.
:::

:::readable Koan.CallInteraction.dispatch_marked_inv Koan.CallInteraction.dispatch_marked_bind_inv (fingerprint := "11555010551308136647")
Each path of a marked declaration's whole call goes through its frame like that, or hits UB at a result's slot or at an argument. The same holds with whatever the caller does next.
:::
