import VersoManual
import Koan.Execution.CallbackRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Whole-program runs with callbacks" =>

:::moduleDocs (fingerprint := "8633517338401511544")
:::

:::readable Koan.CallInteraction.exchange_map Koan.CallInteraction.runOps_map Koan.CallInteraction.run_map (fingerprint := "15151562743908182635")
A mapping between execution modes that respects every operation, function frame and world response also respects each suspended call. It carries an entered callback through its own body, maps each later response, and preserves the whole function run.
:::

:::readable Koan.CallbackWorld.Acts Koan.CallbackWorld.inject Koan.CallbackWorld.tracedOps (fingerprint := "3352148525073638599")
Ordinary dialect events and answers retain their identity inside the callback trace. An instruction, terminator, indirect-call selector or what a call does at a place of a signature uses its usual trace rule, recording each genuine act as an ordinary phase.
:::

:::readable Koan.CallbackWorld.mark Koan.CallbackWorld.erase_mark Koan.CallbackWorld.markedOps Koan.CallbackWorld.markedResponse (fingerprint := "18139624335384909305")
Each executed instruction contributes a timing mark; what a call does at a place of a signature contributes none. The initial transfer to an external declaration carries the mark for that call. Continuing the same invocation after a callback adds its next phase at that position. Erasing timing marks recovers the original actions.
:::

:::readable Koan.CallbackWorld.erase Koan.CallbackWorld.runsFrom Koan.CallbackWorld.observedRuns (fingerprint := "17549735149809705694")
Erasing timing marks through an entire function gives the same state and acts, including nested callbacks. A run can start from an arbitrary traced state. The public entry starts with the module’s real allocations and projects a returned end through the named memories, the escaped handles and the exported globals of the module's own table.
:::
