import VersoManual
import Koan.Execution.CallbackContracts
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Contracts at program and callback entries" =>

:::moduleDocs (fingerprint := "14059603736586305679")
:::

:::readable Koan.CallInteraction.RawRun Koan.CallInteraction.fromBody Koan.CallInteraction.fromBody_allowed (fingerprint := "11296965606067372233")
A caller receives residual fuel together with returned values and state. A callee’s public behavior hides that fuel. A refinement of this behavior supplies the caller with a matching return or an earlier source fault.
:::

:::readable Koan.CallbackWorld.PhasesAt Koan.CallbackWorld.ReplacedAt Koan.CallbackWorld.EntryFor (fingerprint := "3840819504302690386")
Each declaration and signature has a phase guard. Each replaced function has a local entry contract. For a function whose body is unchanged the enclosing program guard governs the entered configurations.
:::

:::readable Koan.CallbackWorld.Conditions Koan.CallbackWorld.Conditions.site (fingerprint := "10800616367228955780")
A caller selects matching inputs, and a declaration selects a compatible callback return before resuming. Callback entry conditions apply to functions that a request actually reaches. These conditions give the local call-site proof for both fixed and selected calls.
:::
