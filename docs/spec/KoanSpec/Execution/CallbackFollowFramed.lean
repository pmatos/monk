import VersoManual
import Koan.Execution.CallbackFollowFramed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The source's step at a guarded pair of framed calls" =>

:::moduleDocs (fingerprint := "14135463114296235584")
:::

:::readable Koan.CallInteraction.CCfg.framed_ub_of_exchange (fingerprint := "13855571504724272655")
UB of the exchange of a call that waits inside a marked frame is UB of its configuration.
:::

:::readable Koan.CallbackWorld.Conditions.stepFramedBack Koan.CallbackWorld.Conditions.stepFramedCallback (fingerprint := "4026085813207005022")
At a guarded pair of calls that wait inside marked frames, take a target callback that returns. The source follows with a callback that returns, with the gate at the next phases. A target callback that never returns is followed by the source's entry of the function that the world invites. In both cases the source may instead allow the target's stream when it hits UB first. The world is asked only for the results that the slots leave to it.
:::

:::readable Koan.CallbackWorld.Setting.stepFramed (fingerprint := "2565667716376756149")
At a guarded pair of framed calls whose exchange the target's branch leaves unfinished, the target's move is not the world's finish. It is a callback that returns or one that never does, and the source follows it.
:::
