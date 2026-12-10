import VersoManual
import Koan.Execution.CallbackFollowBox
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A changed function that the target enters and never leaves" =>

:::moduleDocs (fingerprint := "11395397134316286234")
:::

:::readable Koan.CallInteraction.CCfg.exh_iff_enter (fingerprint := "12704496392567669586")
The paths of an entered frame that run out of fuel are those of the function's entry, at the same fuel.
:::

:::readable Koan.CallbackWorld.BlackBoxes.allows_box (fingerprint := "719003978133780467")
A changed function that the target enters, by a call, a tail call or a callback, and whose entered frame shows a closed stream at every budget, has a body whose runs diverge with that stream. The black box gives the source's entry of the same function on refined values and states, and the source's entered frame allows the stream: it hits UB first, or diverges with a stream that the target's refines.
:::
