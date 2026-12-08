import VersoManual
import Koan.Gpu.CallbackRun
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Callback execution on the core and GPU" =>

:::moduleDocs (fingerprint := "17237022365435697705")
:::

:::readable Koan.Gpu.Callback.Phases Koan.Gpu.Callback.Scripted Koan.Gpu.Callback.surface Koan.Gpu.Callback.ordinary (fingerprint := "17693188085205351660")
Core and GPU calls expose typed Koan values and observed memory units. Genuine dialect events retain their own event and answer when they occur inside an external call. The same script cursor orders both those events and world requests.
:::

:::readable Koan.Gpu.Callback.lift_coreVal Koan.Gpu.Callback.volatileAct Koan.Gpu.Callback.volatileRead Koan.Gpu.Callback.coreVal_types Koan.Gpu.Callback.volatileRead_fits (fingerprint := "1196053526501581994")
Every combined value type has its core representation, which converts back to the original typed value. A volatile access in a callback world reads a plain answer at its own result types. A word that names a callback target does not answer it. The answered access is one ordinary phase at its own position, inside the enclosing external call when it runs in a callback. The world's callback reader accepts that phase for the word.
:::

:::readable Koan.Gpu.Callback.tracedDenote Koan.Gpu.Callback.scriptDenote Koan.Gpu.Callback.scriptHooks Koan.Gpu.Callback.opRules (fingerprint := "3045836075279255056")
Ordinary Core and GPU operations, and what a call does at each place of a signature, use their memory semantics in the executable script. Lifting them into the traced state preserves choices, values and updates to program memory. A volatile access reads its answer from the script at the same cursor as the calls around it. Every event can then be recorded within the active external invocation.

The executable script does the default at the places of a signature, as
the rules with memory in the tree do.
:::

:::readable Koan.Gpu.Callback.run_sound Koan.Gpu.Callback.worldTree (fingerprint := "14142472630959215040")
Every accepted branch of a scripted function at a fixed budget is a path of a relational world that makes the same requests and answers the same volatile accesses. The executable tree starts from this module’s actual allocations with nothing escaped. It records the returned values and memory, a fault, or an exhaustion prefix with the remaining script cursor.
:::
