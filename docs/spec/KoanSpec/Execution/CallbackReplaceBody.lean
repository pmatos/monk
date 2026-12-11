import VersoManual
import Koan.Execution.CallbackReplaceBody
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Replacing a body refines every outcome through callbacks" =>

:::moduleDocs (fingerprint := "9174940971090308589")
:::

:::readable Koan.CallbackWorld.replaceBody_refines (fingerprint := "9174940971090308589")
At the public module entry, replacing a function's body refines every observed outcome of its callers, returns, UB and divergence alike, when the world can reach the changed function through a callback. It assumes `replaceBody_completed`'s hypotheses, that the ops have finitely many outcomes, and that the answer that the world records determines its choice.
:::
