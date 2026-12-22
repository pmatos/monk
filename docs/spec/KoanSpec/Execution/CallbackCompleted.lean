import VersoManual
import Koan.Execution.CallbackCompleted
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Completed paths across replacement" =>

:::moduleDocs (fingerprint := "12883330109156946382")
:::

:::readable Koan.CallbackWorld.Ordinary Koan.CallbackWorld.BlackBoxes Koan.CallbackWorld.program_allowed (fingerprint := "11898580800909644271")
Ordinary operations and selected targets preserve refinement, and so do the places of a call, by the laws of the hooks (`CallbackHooksLaws`). A tail call reaches a changed function only with the default hooks (#293). A named function with a changed body provides its local behavioral contract at its reached inputs. Induction compares completed target paths through ordinary calls, tail calls, repeated callbacks and the remainder of the caller, once the innermost frame is left.
:::

:::readable Koan.CallInteraction.fromBody_completed Koan.CallbackWorld.fromEntry Koan.CallbackWorld.completed_refines (fingerprint := "11360915773054142402")
Each target return or undefined behavior reached from a guarded function entry has a matching source observation. The source may finish at another budget or fault earlier on a refining prefix.
:::
