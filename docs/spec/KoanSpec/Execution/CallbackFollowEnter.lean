import VersoManual
import Koan.Execution.CallbackFollowEnter
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The source follows an entry that never returns" =>

:::moduleDocs (fingerprint := "4507662703011211598")
:::

:::readable Koan.CallbackWorld.allows_of_move (fingerprint := "18284649568233756572")
A source move, when the source allows a stream from where the move goes, allows from before the move every stream that starts with acts which refine the move's and goes on with that stream.
:::

:::readable Koan.CallbackWorld.Conditions.stepEnter Koan.CallbackWorld.Conditions.stepCallback Koan.CallbackWorld.Conditions.stepTail (fingerprint := "11656297257792493601")
A target's call or tail call that enters a function at a guarded pair of frames, or a callback that enters one at a guarded waiting pair, is followed by the source's entry of the function that the guard selects or that the world invites. An unchanged function starts a guarded pair of frames, after acts that the target's refine, at a function that the source can call. A changed one is a black box, so the source allows the target's stream. A source whose pick hits UB first allows it too.
:::
