import VersoManual
import Koan.Execution.CallbackFollowBox
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A changed function that the target enters and never leaves" =>

:::moduleDocs (fingerprint := "9279685864728827530")
:::

:::readable Koan.CallInteraction.CCfg.exh_iff_enter (fingerprint := "12704496392567669586")
With the default hooks, the paths of an entered frame that run out of fuel are those of the function's dispatch, at the same fuel.
:::

:::readable Koan.CallbackWorld.BlackBoxes.allows_call (fingerprint := "14485258844366194539")
A changed function whose dispatch in the target, on values and from a state that refine the source's at its entry condition, shows a closed stream at every budget, has runs that diverge with that stream. The black box speaks of whole dispatches, whichever of the call's entries they take, so the source's dispatch of the same function hits UB after acts that the stream first shows, refined, or shows at every budget a stream that the target's refines.
:::

:::readable Koan.CallbackWorld.BlackBoxes.allows_box (fingerprint := "719003978133780467")
With the default hooks, a changed function that the target enters, and whose entered frame shows a closed stream at every budget, is entered by the source too, and the source's entered frame allows the stream: it hits UB first, or diverges with a stream that the target's refines. A tail call's black box needs it (#293).
:::
