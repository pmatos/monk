import VersoManual
import Koan.Gpu.CallbackRules
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Callback choices in combined core and GPU execution" =>

:::moduleDocs (fingerprint := "13446255601857001061")
:::

:::readable Koan.Gpu.Callback.surface_monotone Koan.Gpu.Callback.lift_coreVal Koan.Gpu.Callback.answer_injective (fingerprint := "7703576860672026640")
The combined dialect presents external calls through core values. Every combined value type has its core representation, which converts back to the original typed value. The event preserves refinement, and a final answer uniquely determines its values and actions.
:::

:::readable Koan.Gpu.Callback.finite (fingerprint := "7725385916005184125")
At any fixed budget the combined dialect has finitely many outcomes consistent with a given world answer stream. This includes instructions reached through the world’s callback requests.
:::

:::readable Koan.Gpu.Callback.admitted (fingerprint := "4469907193622894760")
For an accepted path of the scripted function, the returned values and memory, undefined behavior, stuckness or exhausted prefix occur in the relational execution at exactly the same budget. The phase trace consumes the typed script in order. A script error is reported to the user and supplies no program outcome.
:::
