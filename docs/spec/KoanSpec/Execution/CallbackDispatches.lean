import VersoManual
import Koan.Execution.CallbackDispatches
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Following a direct or selected dispatch" =>

:::moduleDocs (fingerprint := "1430803174424262980")
:::

:::readable Koan.CallInteraction.program Koan.CallInteraction.enter Koan.CallInteraction.dispatch Koan.CallInteraction.resume (fingerprint := "3361212740413734688")
The evaluator dispatches a selected name in its module. A definition enters its own frame. A declaration gives the world the same framed program entry whenever it requests a callback, and is framed when the declaration at the call, whose attributes mark the call's arguments, is marked. Returning values are type-checked and bound before the suspended caller proceeds.
:::

:::readable Koan.CallInteraction.fixed Koan.CallInteraction.picked Koan.CallInteraction.selectedPath (fingerprint := "15776949410594114068")
A direct call selects the named symbol. An indirect call first runs its target-selection rule and can emit acts before reaching the callee. A successful selection followed by the dispatch and caller continuation is a path of the original instruction.
:::

:::readable Koan.CallInteraction.dispatch_up Koan.CallInteraction.resume_ret (fingerprint := "7291310165038496724")
Increasing the budget can replay a completed dispatch to either a definition or a declaration. A return with the expected types resumes the caller on its updated SSA values and the smaller of the remaining budgets.
:::
