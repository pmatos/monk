import VersoManual
import Koan.Execution.CallbackNesting
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Nesting of callback trace prefixes" =>

:::readable Koan.CallbackTrace.depthChange Koan.CallbackTrace.Cursor.add_depth Koan.CallbackTrace.Cursor.step_depth (fingerprint := "10648423961015882518")
At a genuine event the cursor has one frame for each enclosing callback. An internal return additionally requires its own pending frame. A final answer closes that invocation, while a callback request leaves a frame open. Recording a completed ordinary event preserves the enclosing depth.
:::

:::readable Koan.CallbackTrace.Recorded Koan.CallbackTrace.Recorded.empty Koan.CallbackTrace.Recorded.next Koan.CallbackTrace.Recorded.project (fingerprint := "11129268122530234697")
Execution accumulates acts newest first. Tracking the number of open invocations from the empty prefix gives a successful public projection of the chronological prefix at every step. Expanding that projection recovers the complete ordered prefix.
:::

:::readable Koan.CallBoundary.depth Koan.CallbackWorld.transferDepth Koan.CallbackWorld.step_depth Koan.CallbackWorld.Reader.word_depth (fingerprint := "616414633709546504")
The actual response rule has precisely the nesting effect the observer expects. Final replies close their invocation. Both a valid new callback and a promise violation record a request, so a stopped execution retains the pending request without inventing a return.
:::
