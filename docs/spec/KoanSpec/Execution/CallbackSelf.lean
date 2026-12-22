import VersoManual
import Koan.Execution.CallbackSelf
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A module compared with itself across callbacks" =>

:::moduleDocs (fingerprint := "12304252670713972007")
:::

:::readable Koan.CallbackWorld.sameGate Koan.CallbackWorld.entry_self Koan.CallbackWorld.tailEntry_self Koan.CallbackWorld.Tables.self Koan.CallbackWorld.BlackBoxes.self (fingerprint := "1224804718967805864")
Equal phases in equal states guard every declaration. When a call enters its callee in one way (`EntersOnce`), as with the default hooks, entering one function twice on the same values from the same state gives the same frame, and so does a tail call's entry. A module has the same tables as itself, and no function of it changes, so it needs no black box.
:::

:::readable Koan.CallbackWorld.dvals_refl Koan.CallbackWorld.Conditions.self Koan.CallbackWorld.completed_refines_self (fingerprint := "8860232013816541120")
Lists of typed values refine themselves when values do. Equality of configurations, entries and phases meets every condition of the comparison. The caller's selection is the target's own. So is a tail call's, whose callee is entered on the same values from the states with the caller's frame left. An invited callback reaches the same state on both sides. A return of the callback is its own matching source return. So the hypotheses of the theorem on completed paths hold together for one module on both sides. They hold given hooks that obey their laws and enter a callee in one way, reflexive refinement of values and acts, a monotone surface and blocks that are all ordinary. Since no function changes, the contract at a replaced call is never consulted.
:::
