import VersoManual
import Koan.Execution.CallbackHooks
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The hooks in a run with callbacks" =>

:::moduleDocs (fingerprint := "14127290005551045591")
:::

:::readable Koan.CallbackWorld.CallbackHooksLaws Koan.CallbackWorld.CallbackHooksLaws.of_default (fingerprint := "10225682039147245737")
The theorems on runs with callbacks ask two laws of the hooks of the marked run, at one naming of its memories: they show nothing, and they are monotone in the traced layer, which makes what they give as a call's results monotone once the callee's frame is left. The default hooks obey both.
:::

:::readable Koan.CallbackWorld.mark_mapActs_pure Koan.CallbackWorld.markedOps_hooksDefault (fingerprint := "4407679599237670265")
Marking the acts of a pure computation, after renaming them, leaves it pure. So a dialect whose places do the default in the traced layer does the default in the marked run with callbacks too: its places there make no slot, give each argument and result as it is, and show no step.
:::
