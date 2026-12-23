import VersoManual
import Koan.Execution.CallbackRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "World choices at refining callback boundaries" =>

:::moduleDocs (fingerprint := "7909232678980610385")
:::

:::readable Koan.CallbackWorld.step_answer Koan.CallbackWorld.Choice.answerOf_injective Koan.CallbackWorld.respond_finite (fingerprint := "16952264546012871160")
A world fixes the answer at a position. A callback request identifies its function, typed arguments and actions. Its response is distinguishable from a final answer. If the event language preserves the whole final payload, at most one world choice produces a given answer at that position, including a request whose execution faults.
:::

:::readable Koan.CallbackWorld.RelatedBoundary Koan.CallbackWorld.prepare_refines (fingerprint := "3750833462496586898")
Pair original call arguments with original arguments and callback returns with callback returns. The respective values refine. Apply the same world actions at related states, then translate pointers using the common escaped-handle table. The translated argument or result values agree and the resulting states still refine.
:::

:::readable Koan.CallbackWorld.Tables Koan.CallbackWorld.Tables.grant Koan.CallResponse.mapFunc (fingerprint := "6110197233287024308")
Corresponding modules agree on declaration permissions, parameter and result types, result attributes, exported status and function allocations. Looking up a granted function in one selects its corresponding function in the other. A final response keeps its original values, and an invocation changes only its program function.
:::

:::readable Koan.CallbackWorld.Surface.Monotone Koan.CallbackWorld.event_refines Koan.CallbackWorld.step_refines Koan.CallbackWorld.returnedRefinement Koan.CallbackWorld.phaseEventRefinement (fingerprint := "6731071111053726860")
The external event exposes refining arguments and visible bytes. A callback return exposes its values and the bytes then visible to the world. The incoming pointers escape before comparing the two handle tables. When those lists agree and the states refine, a choice that succeeds or faults in the target can be made in the source with a refining event and the corresponding control transfer.
:::
