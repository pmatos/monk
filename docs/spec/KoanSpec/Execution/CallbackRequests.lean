import VersoManual
import Koan.Execution.CallbackRequests
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Requests admitted at a guarded boundary" =>

:::moduleDocs (fingerprint := "12078547995915812342")
:::

:::readable Koan.CallbackWorld.selected Koan.CallbackWorld.marks Koan.CallbackWorld.acts_marks Koan.CallbackWorld.mark_path Koan.CallbackWorld.resultTrace Koan.CallbackWorld.marked_iff (fingerprint := "8653723029882413209")
A response that enters a callback identifies a function in the current table. Its marked trace carries exactly one world phase. Starting a declaration can add an instruction mark, while a response after a callback uses the existing call. Removing marks preserves the recorded phase and answer.
:::

:::readable Koan.CallbackWorld.enterBody Koan.CallbackWorld.enterBody_up Koan.CallbackWorld.boundaryGuard (fingerprint := "15901597950314070929")
The callback enters a real function frame at the available budget. Source and target compare returned or incoming values, memory refinement, and the escaped-handle order after those values become visible. More fuel replays the same completed callback.
:::

:::readable Koan.CallbackWorld.Invited Koan.CallbackWorld.Invited.named Koan.CallbackWorld.Invited.equal Koan.CallbackWorld.matches_invited (fingerprint := "229899593797314950")
The world chooses a single typed response at paired guarded boundaries. A legal callback reaches its corresponding local function on the same arguments. Identical initial states in one module give identical callback states. A violated promise yields the attempted request followed by undefined behavior.
:::
