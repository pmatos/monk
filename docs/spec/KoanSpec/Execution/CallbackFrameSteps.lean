import VersoManual
import Koan.Execution.CallbackFrameSteps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The moves into and out of a marked call's frame are steps" =>

:::moduleDocs (fingerprint := "18247443481583344869")
:::

:::readable Koan.CallInteraction.CCfg.frame_exh (fingerprint := "10641591997370417778")
A marked call that runs out of fuel inside its frame makes its caller do so. This comes after the call's picking, slots and arguments.
:::

:::readable Koan.CallInteraction.CCfg.Move.tStep_frame Koan.CallInteraction.CCfg.Move.tStep_frameFinish Koan.CallInteraction.CCfg.Move.tStep_frameCallback Koan.CallInteraction.CCfg.Move.tStep_frameBack (fingerprint := "17418260785939524168")
Suppose a call's places show nothing, and every op and every response of the world shows exactly its step. Then each move into, inside and out of a marked call's frame is a step over half steps. These are the move into the frame, the moves through the callbacks the world makes from inside it, and the move out when the world finishes the call.
:::
