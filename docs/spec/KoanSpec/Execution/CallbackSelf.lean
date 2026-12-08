import VersoManual
import Koan.Execution.CallbackSelf
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A module compared with itself across callbacks" =>

:::moduleDocs (fingerprint := "18112076620969583400")
:::

:::readable Koan.CallbackWorld.sameGate Koan.CallbackWorld.entry_self Koan.CallbackWorld.Tables.self Koan.CallbackWorld.BlackBoxes.self (fingerprint := "7273940698907637484")
Equal phases in equal states guard every declaration. Entering one function twice on the same values gives the same frame. A module has the same tables as itself, and no function of it changes, so it needs no black box.
:::

:::readable Koan.CallbackWorld.dvals_refl Koan.CallbackWorld.Conditions.self Koan.CallbackWorld.completed_refines_self (fingerprint := "12596056315383726295")
Lists of typed values refine themselves when values do. Equality of configurations, entries and phases meets every condition of the comparison. The caller's selection is the target's own. So is a tail call's, whose callee is entered on the same values from the states with the caller's frame left. An invited callback reaches the same state on both sides. A return of the callback is its own matching source return. So the hypotheses of the theorem on completed paths hold together for one module on both sides. They hold given reflexive refinement of values and acts, a monotone surface and blocks that are all ordinary. Since no function changes, the contract at a replaced call is never consulted.
:::
