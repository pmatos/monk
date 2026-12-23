import VersoManual
import Koan.Execution.CallbackContracts
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Contracts at program and callback entries" =>

:::moduleDocs (fingerprint := "16452325803202894756")
:::

:::readable Koan.CallInteraction.RawRun Koan.CallInteraction.fromBody Koan.CallInteraction.fromBody_allowed (fingerprint := "11296965606067372233")
A caller receives residual fuel together with returned values and state. A callee’s public behavior hides that fuel. A refinement of this behavior supplies the caller with a matching return or an earlier source fault.
:::

:::readable Koan.CallbackWorld.PhasesAt Koan.CallbackWorld.ReplacedAt Koan.CallbackWorld.EntryFor Koan.CallbackWorld.TailEntryFor (fingerprint := "11589402332452055855")
Each declaration and signature has a phase guard. Each replaced function has a local entry contract. For a function whose body is unchanged its entry guard (`Entry`) pairs the entered configurations, each of the source's entries with each of the target's that it refines. A tail call's entry condition does so for its entries in the caller's place (`TailEntry`); a replaced function's contract applies at the states with the caller's frame left.
:::

:::readable Koan.CallbackWorld.Conditions Koan.CallbackWorld.Conditions.site Koan.CallbackWorld.Conditions.tailSite Koan.CallbackWorld.Tables.tailCallable (fingerprint := "5782564815873288670")
A caller selects matching inputs, and a declaration selects a compatible callback return before resuming. Across the entry of a marked declaration's frame, the source has an entry with the same slots, whose acts the target's refine and whose phase the gate pairs with the target's (`frames`), so a marked call that returns is allowed through its frame. Callback entry conditions apply to functions that a request actually reaches. These conditions give the local call-site proof for both fixed and selected calls. A tail call’s guard gives the entry condition of the function it selects. For an unchanged function the callee in the caller's place allows the target's from each guarded pair of tail entries. A changed function's contract speaks of its dispatch from the states with the caller's frame left, which is the callee in the caller's place only when the places of both modules' functions do the default (#293). The target can tail-call each symbol that the source can, since renaming keeps parameter types, result types and result attributes.
:::
