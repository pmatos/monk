import VersoManual
import Koan.Execution.CallbackTrace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Observing nested callbacks" =>

:::moduleDocs (fingerprint := "8262330308395210611")
:::

:::readable Koan.CallbackTrace.Phase Koan.CallbackTrace.Observation Koan.CallbackTrace.Exchange Koan.CallbackTrace.Observation.phases Koan.CallbackTrace.Exchange.phases Koan.CallbackTrace.callback_phases (fingerprint := "12549159339717443080")
A public observation begins with an actual dialect event. An external call can contain callback requests, each with its own ordered nested events, optional return and continuation. A missing return represents a suspended request. Expanding this tree recovers the chronological internal exchange phases. A callback return belongs to its enclosing call.
:::

:::readable Koan.CallbackTrace.Finished Koan.CallbackTrace.Finished.wrap Koan.CallbackTrace.Finished.wrap_suffix Koan.CallbackTrace.Frame Koan.CallbackTrace.Cursor Koan.CallbackTrace.Frame.act Koan.CallbackTrace.Frame.push Koan.CallbackTrace.Frame.more (fingerprint := "12014938146150292294")
The projection keeps a stack of pending requests. Each frame stores completed callbacks of the same invocation, the active request and its nested events. A subsequent request continues the original call after receiving the previous callback’s result.
:::

:::readable Koan.CallbackTrace.Frame.appendAct Koan.CallbackTrace.Frame.answerAct Koan.CallbackTrace.Frame.moreAct Koan.CallbackTrace.Cursor.add Koan.CallbackTrace.Cursor.step Koan.CallbackTrace.Cursor.observe Koan.CallbackTrace.project (fingerprint := "15479571010932593052")
An ordinary completed event appends to the current callback or root trace. A request opens a frame. A return resumes the innermost pending invocation and either closes it or begins another callback there. Observing an unfinished cursor preserves every pending request and nested event. A return without a pending invocation cannot be projected.
:::

:::readable Koan.CallbackTrace.Cursor.phases Koan.CallbackTrace.Cursor.add_phases Koan.CallbackTrace.fresh_phases Koan.CallbackTrace.Cursor.step_phases Koan.CallbackTrace.Cursor.observe_phases Koan.CallbackTrace.project_phases (fingerprint := "9937522412733555198")
Appending an event or answering a pending request extends the flattened execution by exactly its new phases. For any successful projection, flattening the observer’s tree recovers the input in its original order, including the last incomplete request.
:::
