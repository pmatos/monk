import VersoManual
import Koan.Execution.CallbackObservedEnds
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Observing completed callback runs" =>

:::moduleDocs (fingerprint := "6956568780401478949")
:::

:::readable Koan.CallbackWorld.globals_replaceBody Koan.CallbackWorld.callableNames_replaceBody Koan.CallbackWorld.runItems_replaceBody Koan.CallbackWorld.funcId_replaceBody Koan.CallbackWorld.Tables.replaceBody (fingerprint := "2511010765025608477")
Replacement changes one function body in the current table. It preserves global allocations, the order of definitions and external declarations, and so the run items, function handles, signatures and declaration promises. The run items (`RunItems.ofTable`) depend on no function body, so one set of them serves both modules. Visibility is different: `Permissions.exported` sees the whole function, so `Tables.replaceBody` takes as the hypothesis `link` that it does not depend on the replaced body. A world request therefore refers to the same symbol on both sides.
:::

:::readable Koan.CallInteraction.run_enter Koan.CallbackWorld.fromEntry_iff (fingerprint := "16960126047452351821")
The public function entry and the callback entry execute the same framed body. The caller uses the leftover fuel internally. Dropping that budget yields exactly the function’s end result, memory and trace.
:::

:::readable Koan.CallInteraction.view Koan.CallInteraction.outcomeView Koan.CallInteraction.observable_view Koan.CallbackWorld.snapshot Koan.CallbackWorld.observed_eq_view (fingerprint := "17299470792409730131")
A completed public return presents its values, escaped handles, the module's exported globals and reachable allocation data. Taking this view commutes with the observation of a run, including UB, silent divergence and an infinite sequence of world events.
:::

:::readable Koan.CallInteraction.outcomeView_refines Koan.CallbackWorld.snapshot_refines Koan.CallbackWorld.replaceBody_completed (fingerprint := "13251545544673718217")
Refinement of the returned values and traced state carries through the public memory view. For guarded callers this establishes refinement of their completed observations after the replacement, including a call to the changed body from a suspended declaration.
:::
