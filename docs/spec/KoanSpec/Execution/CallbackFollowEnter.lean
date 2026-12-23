import VersoManual
import Koan.Execution.CallbackFollowEnter
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The source follows an entry that never returns" =>

:::moduleDocs (fingerprint := "13025762313920776329")
:::

:::readable Koan.CallbackWorld.allows_of_move (fingerprint := "13495944998419018211")
A source move, when the source allows a stream from where the move goes, allows from before the move every stream that starts with acts which refine the move's and goes on with that stream.
:::

:::readable Koan.CallbackWorld.Conditions.stepEnter Koan.CallbackWorld.Conditions.stepCallback Koan.CallbackWorld.Conditions.stepTail (fingerprint := "7122528258858915121")
A target's call or tail call that enters a function at a guarded pair of frames, or a callback that enters one at a guarded waiting pair, is followed by the source's entry of the function that the guard selects or that the world invites. An unchanged function's entry is allowed by the source's: by UB of the source's call, or by an entry that starts a guarded pair of frames, after acts that the target's refine, at a function that the source can call. A changed one is a black box, so the source's dispatch, and so the source, allows the target's stream; a tail call's black box needs the default at the places of both modules' functions (#293). A source whose pick hits UB first allows it too.
:::
