import VersoManual
import Koan.Execution.CallbackFollowWorld
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The source follows a request and a callback's return" =>

:::moduleDocs (fingerprint := "6917926183310069536")
:::

:::readable Koan.CallInteraction.CCfg.ub_of_exchange (fingerprint := "7454865803058537151")
UB of a waiting declaration's exchange, at any budget, is UB of its configuration.
:::

:::readable Koan.CallbackWorld.Conditions.matches_wait Koan.CallbackWorld.Conditions.stepRequest Koan.CallbackWorld.Conditions.stepFrame Koan.CallbackWorld.Conditions.stepBack (fingerprint := "12334035970860073728")
At phases that the gate relates, the world makes the same transfer to the source and to the target. A target's request of a declaration at a guarded pair of frames is followed by the source's request of the same declaration, waiting at phases that the gate relates, or the source allows the target's stream when its pick hits UB first. A target's call of a marked declaration that enters its frame is followed so too, by the source's call that enters the same declaration's frame with the same slots (`Conditions.frames`). A target's callback that returns at a guarded waiting pair is followed by a source callback that returns, whose acts the target's refine, with the gate at the next phases (`Conditions.resumes`), or the source allows the target's stream when its callback hits UB first.
:::
