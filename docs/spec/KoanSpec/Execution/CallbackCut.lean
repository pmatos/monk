import VersoManual
import Koan.Execution.CallbackCut
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Cutting a callback run to a smaller budget" =>

:::moduleDocs (fingerprint := "18297418888925502249")
:::

:::readable Koan.CallInteraction.CutEnd Koan.CallInteraction.Cut Koan.CallInteraction.CutEnd.after Koan.CallInteraction.CutEnd.of_prefix Koan.CallInteraction.CutEnd.map Koan.CallInteraction.notStuck_of_map (fingerprint := "3350350746491385967")
A path is cut to a budget `j` steps smaller in one of three ways. A return that left at least `j` steps returns with `j` fewer left. UB is the same UB. Or the path runs out of fuel after a prefix of its marked trace. The third way has no side condition, so it overlaps the other two and gives no bound on how far the cut path gets. A trace before the path, or the same change to the traced state at its end, keeps it cut.
:::

:::readable Koan.CallInteraction.Cut.ret Koan.CallInteraction.Cut.exhausted Koan.CallInteraction.Cut.stuck Koan.CallInteraction.Cut.bind Koan.CallInteraction.Cut.bindResult Koan.CallInteraction.Cut.frame Koan.CallInteraction.Cut.tail Koan.CallInteraction.Cut.callWith Koan.CallInteraction.Cut.tailBody (fingerprint := "12798284926221825405")
Cutting follows the parts of a program. A first part that does not depend on fuel stays as it is. When a first part that spends fuel runs out of it, the whole does. Entering a frame, and running a tail call’s callee in its caller’s place, keep the cut.
A tail call's hop keeps it when its callee's bodies do.
:::

:::readable Koan.CallInteraction.exchange_cut Koan.CallInteraction.runOps_cut Koan.CallInteraction.enter_cut (fingerprint := "1451963866574363197")
Every path of a program with callbacks that is not stuck cuts to a smaller budget. That includes its exchanges with the world and the functions the world calls back.
:::

:::readable Koan.CallInteraction.interactCall_cut (fingerprint := "9364354385867384233")
An interactive call's paths cut to a smaller budget when the world's rule's do: a marked declaration's frame runs the same slots, copies and results around it, at either budget.
:::
