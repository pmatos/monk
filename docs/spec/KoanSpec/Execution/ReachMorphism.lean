import VersoManual
import Koan.Execution.ReachMorphism
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Transporting execution along reachable functions" =>

:::moduleDocs (fingerprint := "2273477998798709847")
:::

:::readable Koan.MonadMorphism.identity Koan.MonadMorphism.MapsReachable Koan.MonadMorphism.afterCheck (fingerprint := "13595749273169627252")
A monad morphism transports an interpreter between two execution models. Its instruction equations need only hold at the operations of the current function and its possible callees. Refused operands and call checks carry the same failure.
:::

:::readable Koan.Func.runOps_map_reachable Koan.Func.run_map_reachable (fingerprint := "16988428009155291700")
The transport holds through jumps, returns, local calls and recursive frames. Induction on the fuel budget establishes equality of the complete entry run.
:::
