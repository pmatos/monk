import VersoManual
import Koan.Execution.CallbackCompleted
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Completed paths across replacement" =>

:::moduleDocs (fingerprint := "8980027577565916481")
:::

:::readable Koan.CallbackWorld.Ordinary Koan.CallbackWorld.BlackBoxes Koan.CallbackWorld.program_allowed (fingerprint := "16856182965356239964")
Ordinary operations and selected targets preserve refinement. A named function with a changed body provides its local behavioral contract at its reached inputs. Induction compares completed target paths through ordinary calls, tail calls, repeated callbacks and the remainder of the caller.
:::

:::readable Koan.CallInteraction.fromBody_completed Koan.CallbackWorld.fromEntry Koan.CallbackWorld.completed_refines (fingerprint := "12947193187950101894")
Each target return or undefined behavior reached from a guarded function entry has a matching source observation. The source may finish at another budget or fault earlier on a refining prefix.
:::
