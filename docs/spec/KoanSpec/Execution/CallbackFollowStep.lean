import VersoManual
import Koan.Execution.CallbackFollowStep
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The source's step at a guarded pair of frames" =>

:::moduleDocs (fingerprint := "8224290320269318465")
:::

:::readable Koan.CallbackWorld.Setting.stepFrame (fingerprint := "8224290320269318465")
At a guarded pair of frames whose source is framed, the source follows the target's move. It follows an op by its own rule and a jump, an entry that never returns by the entered function, and a call that returns as a whole. A request whose exchange the target's branch finishes is followed as one call that returns, the source skipping the target's moves up to the finish. A request whose exchange is never finished is followed by the source's request. A marked call is followed in the same two ways: as a whole call that returns through its frame, or by the source's call that enters the same frame.
:::
