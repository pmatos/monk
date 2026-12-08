import VersoManual
import Koan.Execution.CallbackPath
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Partial exchange paths to a later phase" =>

:::moduleDocs (fingerprint := "351507973979294564")
:::

:::readable Koan.CallInteraction.PathToPhase (fingerprint := "13466438894845954826")
A partial exchange from a waiting declaration to a later phase: the responses and callback bodies the target has run, the trace they showed, and the state and phase it waits at. The request's phase is `refl`; a callback's response and body and `CCfg.Move.back`'s resume compose one `resume` step.
:::

:::readable Koan.CallInteraction.PathToPhase.completed (fingerprint := "17746580710078968397")
A path that ends at a phase the world finishes is a completed exchange: the target's whole dispatch from the request returns, with the path's trace followed by the finish response's.
:::
