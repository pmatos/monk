import VersoManual
import Koan.Gpu.CallbackRun
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Callback execution on the core and GPU" =>

:::moduleDocs (fingerprint := "15119302515031661442")
:::

:::readable Koan.Gpu.Callback.Phases Koan.Gpu.Callback.Scripted Koan.Gpu.Callback.surface Koan.Gpu.Callback.ordinary (fingerprint := "17693188085205351660")
Core and GPU calls expose typed Koan values and observed memory units. Genuine dialect events retain their own event and answer when they occur inside an external call. The same script cursor orders both those events and world requests.
:::

:::readable Koan.Gpu.Callback.tracedDenote Koan.Gpu.Callback.scriptDenote Koan.Gpu.Callback.opRules (fingerprint := "14495403012179755997")
Ordinary Core and GPU operations use their memory semantics in the executable script. Lifting them into the traced state preserves choices, values and updates to program memory. Their events can then be recorded within the active external invocation.
:::

:::readable Koan.Gpu.Callback.run_sound Koan.Gpu.Callback.worldTree (fingerprint := "4034642973604999435")
Every accepted branch of a scripted function at a fixed budget is a path of a relational world that makes the same requests. The executable tree starts from this module’s actual allocations with nothing escaped. It records the returned values and memory, a fault, or an exhaustion prefix with the remaining script cursor.
:::
