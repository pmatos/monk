import VersoManual
import Koan.Execution.CallbackFollowWait
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The source's step at a guarded waiting pair" =>

:::moduleDocs (fingerprint := "4268510102884467168")
:::

:::readable Koan.CallbackWorld.Setting.stepWait (fingerprint := "4268510102884467168")
At a guarded waiting pair whose exchange the target's branch leaves unfinished, the target's move is not the world's `finish`. It is a callback that returns, followed by the source's callback that returns, or a callback that never does, followed by the source's entry of the invited function.
:::
