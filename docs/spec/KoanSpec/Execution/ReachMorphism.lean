import VersoManual
import Koan.Execution.ReachMorphism
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Transporting execution along reachable functions" =>

:::moduleDocs (fingerprint := "13922281606116584802")
:::

:::readable Koan.MonadMorphism.identity Koan.MonadMorphism.MapsReachable Koan.MonadMorphism.afterCheck Koan.MonadMorphism.except_callWith_entered (fingerprint := "7046319643289079885")
A monad morphism transports an interpreter between two execution models. Its instruction equations need only hold at the operations of the current function and its possible callees, tail callees included. Refused operands and call checks carry the same failure. A {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] maps to the call in the other model when its callee's body maps there at each entry the call can make.
:::

:::readable Koan.Func.runOps_map_reachable Koan.Func.run_map_reachable (fingerprint := "8433468688647963904")
The transport holds through jumps, returns, local calls, tail calls and recursive frames. Induction on the fuel budget establishes equality of the complete entry run.
:::
