import VersoManual
import Koan.Execution.CallbackPath
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Partial exchange paths to a later phase" =>

:::moduleDocs (fingerprint := "5827122889364309188")
:::

:::readable Koan.CallInteraction.PathToPhase Koan.CallInteraction.PathToPhase.append (fingerprint := "427962063565460953")
A partial exchange from a waiting declaration to a later phase: the responses and callback bodies the target has run, the trace they showed, and the phase, state and budget it stops at. The request's phase is `refl`, which stops at its own budget; a callback's response and body and `CCfg.Move.back`'s resume compose one `resume` step; `append` follows a path by another from its endpoint at the budget it stops at.
:::

:::readable Koan.CallInteraction.PathToPhase.completed (fingerprint := "12380709373872093362")
A path that ends at a phase the world finishes is a completed exchange: the target's whole dispatch from the request returns, with the path's trace followed by the finish response's.
:::
