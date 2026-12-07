import VersoManual
import Koan.Execution.CallbackHooks
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The default hooks in a run with callbacks" =>

:::moduleDocs (fingerprint := "4407679599237670265")
:::

:::readable Koan.CallbackWorld.mark_mapActs_pure Koan.CallbackWorld.markedOps_hooksDefault (fingerprint := "4407679599237670265")
Marking the acts of a pure computation, after renaming them, leaves it pure. So a dialect whose places do the default in the traced layer does the default in the marked run with callbacks too: its places there make no slot, give each argument and result as it is, and show no step.
:::
