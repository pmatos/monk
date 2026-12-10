import VersoManual
import Koan.Execution.CallbackDiverges
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Divergence through callbacks refines" =>

:::moduleDocs (fingerprint := "12630745009894262277")
:::

:::readable Koan.Stream.Closed.of_isRefinedBy (fingerprint := "17030550585141538879")
A stream that a closed stream refines is closed.
:::

:::readable Koan.CallbackWorld.Setting.ofConditions (fingerprint := "15204050805217667706")
The assumptions of `completed_refines`, with ops that have finitely many outcomes and a world whose recorded answer determines its choice, give the setting of the divergence proof, the eligible functions being the entry and every function that the source can call.
:::

:::readable Koan.CallbackWorld.Setting.diverges_refines (fingerprint := "17032824999612011828")
In that setting, every diverging outcome of a target's entry of an eligible function, silent or with acts forever, is refined by an outcome of the source's entry, which the guard pairs with it: UB after acts that the target's stream first shows, refined, or a divergence whose stream the target's refines.
:::
