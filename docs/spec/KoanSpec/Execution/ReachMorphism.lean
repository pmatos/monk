import VersoManual
import Koan.Execution.ReachMorphism
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Transporting execution along reachable functions" =>

:::moduleDocs (fingerprint := "1666986682971747447")
:::

:::readable Koan.MonadMorphism.identity Koan.MonadMorphism.MapsReachable Koan.MonadMorphism.afterCheck (fingerprint := "7077482436086340672")
A monad morphism transports an interpreter between two execution models. Its instruction equations need only hold at the operations of the current function and its possible callees, tail callees included. Refused operands and call checks carry the same failure.
:::

:::readable Koan.Func.runOps_map_reachable Koan.Func.run_map_reachable (fingerprint := "8433468688647963904")
The transport holds through jumps, returns, local calls, tail calls and recursive frames. Induction on the fuel budget establishes equality of the complete entry run.
:::
