import VersoManual
import Koan.Execution.CallbackReplaceBody
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Replacing a body refines every outcome through callbacks" =>

:::moduleDocs (fingerprint := "15074255813132295007")
:::

:::readable Koan.CallbackWorld.replaceBody_refines (fingerprint := "15074255813132295007")
At the public module entry, replacing a function's body refines every observed outcome of its callers, returns, UB and divergence alike, when the world can reach the changed function through a callback. It assumes `replaceBody_completed`'s hypotheses, among them the laws of the hooks and the default at the places of the function that runs and of the module's functions where a tail call may reach the changed function (#293), that the ops and the hooks have finitely many outcomes, and that the answer that the world records determines its choice.
:::
